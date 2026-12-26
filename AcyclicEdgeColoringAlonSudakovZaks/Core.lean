module

public import AcyclicEdgeColoringAlonSudakovZaks.Defs
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Tauto
public import Mathlib.Tactic

@[expose] public section

open Finset

open scoped Classical

namespace Matboy

set_option maxHeartbeats 1000000

variable {V : Type*}

lemma fresh {p q : Finset ℕ} (h : q.card < p.card) :
    ∃ a ∈ p, a ∉ q := by
  by_contra hn
  apply Nat.not_le_of_gt h
  apply card_le_card
  intro a ha
  by_contra hq
  exact hn ⟨a, ha, hq⟩

/-- Greedy extension by a colour absent from all remaining lists. -/
lemma greedy (p : Finset ℕ) (N : Finset V)
    (S : V → Finset ℕ) (m : ℕ)
    (hs : ∀ i ∈ N, (S i).card ≤ m)
    (hn : N.card ≤ p.card)
    (hcap : N.Nonempty → N.card * m < p.card) :
    ∃ f, Fits p N S f := by
  have step (x : V) (t : Finset V) (hx : x ∉ t) :
      (insert x t).card * m = t.card * m + m := by
    rw [card_insert_of_notMem hx]
    exact Nat.succ_mul _ _
  have cover : ∀ T : Finset V,
      (∀ i ∈ T, (S i).card ≤ m) →
      ∃ U : Finset ℕ, U.card ≤ T.card * m ∧
        ∀ i ∈ T, S i ⊆ U := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨∅, by simp⟩
    | @insert x t hx ih =>
      intro h
      obtain ⟨U, hU, hu⟩ :=
        ih (fun i hi => h i (mem_insert.mpr (.inr hi)))
      refine ⟨U ∪ S x, ?_, ?_⟩
      · rw [step x t hx]
        exact (card_union_le _ _).trans
          (Nat.add_le_add hU (h x (mem_insert_self _ _)))
      · intro i hi a ha
        rcases mem_insert.mp hi with e | hi
        · subst i
          exact mem_union.mpr (.inr ha)
        · exact mem_union.mpr (.inl (hu i hi ha))
  induction N using Finset.induction_on generalizing p with
  | empty =>
    exact ⟨fun _ => 0, by simp [Fits]⟩
  | @insert x t hx ih =>
    have h := hcap ⟨x, mem_insert_self _ _⟩
    obtain ⟨U, hU, hu⟩ := cover _ hs
    obtain ⟨a, ha, hout⟩ := fresh (lt_of_le_of_lt hU h)
    rw [step x t hx] at h
    rw [card_insert_of_notMem hx] at hn
    have he := card_erase_of_mem ha
    have hs' : ∀ i ∈ t, (S i).card ≤ m :=
      fun i hi => hs i (mem_insert.mpr (.inr hi))
    have hn' : t.card ≤ (p.erase a).card := by omega
    have hc' : t.Nonempty → t.card * m < (p.erase a).card := by
      intro ht
      have ht' := card_pos.mpr ht
      by_cases hm : m = 0
      · rw [hm, Nat.mul_zero]
        omega
      · omega
    have prev : ∃ f, Fits (p.erase a) t S f := by
      apply ih <;> assumption
    obtain ⟨f, hf⟩ := prev
    let g : V → ℕ := fun i => if i = x then a else f i
    have gx : g x = a := by simp [g]
    have gt (i : V) (hi : i ∈ t) : g i = f i := by
      have ne : i ≠ x := fun e => hx (e ▸ hi)
      simp [g, ne]
    refine ⟨g, ?_⟩
    intro i hi j hj
    have ai : a ∉ S i := fun e => hout (hu i hi e)
    have aj : a ∉ S j := fun e => hout (hu j hj e)
    rcases mem_insert.mp hi with ei | hi <;>
      rcases mem_insert.mp hj with ej | hj
    · subst i
      subst j
      rw [gx]
      exact ⟨ha, fun _ => rfl, .inl ai⟩
    · subst i
      rw [gx, gt j hj]
      have hfj := mem_erase.mp (hf j hj j hj).1
      exact ⟨ha, fun e => (hfj.1 e.symm).elim, .inl aj⟩
    · subst j
      rw [gt i hi, gx]
      have hfi := mem_erase.mp (hf i hi i hi).1
      exact ⟨hfi.2, fun e => (hfi.1 e).elim, .inr ai⟩
    · rw [gt i hi, gt j hj]
      have hij := hf i hi j hj
      exact ⟨(mem_erase.mp hij.1).2, hij.2⟩

/-- Three lists of size at most two in five colours admit
    a pair whose union has size at most three. -/
lemma arrange (p : Finset ℕ) (N : Finset V)
    (S : V → Finset ℕ) (hp : p.card = 5)
    (hn : N.card = 3)
    (hs : ∀ i ∈ N, (S i).card ≤ 2 ∧ S i ⊆ p) :
    ∃ x y z : V, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      N = {x, y, z} ∧ (S x ∪ S y).card ≤ 3 := by
  obtain ⟨x, y, z, hxy, hxz, hyz, e⟩ := card_eq_three.mp hn
  obtain ⟨hx, px⟩ := hs x (by simp [e])
  obtain ⟨hy, py⟩ := hs y (by simp [e])
  obtain ⟨hz, pz⟩ := hs z (by simp [e])
  by_cases h₁ : (S x ∪ S y).card ≤ 3
  · exact ⟨x, y, z, hxy, hxz, hyz, e, h₁⟩
  by_cases h₂ : (S y ∪ S z).card ≤ 3
  · refine ⟨y, z, x, hyz, hxy.symm, hxz.symm, ?_, h₂⟩
    rw [e]
    apply Finset.ext
    intro w
    simp only [mem_insert, mem_singleton]
    tauto
  refine ⟨x, z, y, hxz, hxy, hyz.symm, ?_, ?_⟩
  · rw [e]
    apply Finset.ext
    intro w
    simp only [mem_insert, mem_singleton]
    tauto
  · have sub : (S x ∪ S y) ∪ S z ⊆ p := by
      intro a ha
      rcases mem_union.mp ha with h | h
      · exact (mem_union.mp h).elim
          (fun h' => px h') (fun h' => py h')
      · exact pz h
    have hU := card_le_card sub
    have hI : ((S x ∪ S y) ∩ S z).card ≤
        (S x ∩ S z).card + (S y ∩ S z).card := by
      apply le_trans _ (card_union_le _ _)
      apply card_le_card
      intro a ha
      simp only [mem_inter, mem_union] at ha ⊢
      tauto
    have e₁ := card_union_add_card_inter (S x) (S z)
    have e₂ := card_union_add_card_inter (S y) (S z)
    have e₃ := card_union_add_card_inter (S x ∪ S y) (S z)
    omega

/-- Exceptional case d = 3, k = 5, |N| = 3. -/
lemma three (p : Finset ℕ) (N : Finset V)
    (S : V → Finset ℕ) (hp : p.card = 5)
    (hn : N.card = 3)
    (hs : ∀ i ∈ N, (S i).card ≤ 2 ∧ S i ⊆ p) :
    ∃ f, Fits p N S f := by
  obtain ⟨x, y, z, hxy, hxz, hyz, e, hsmall⟩ :=
    arrange p N S hp hn hs
  have hx := (hs x (by simp [e])).1
  have hy := (hs y (by simp [e])).1
  have hz := (hs z (by simp [e])).1
  have fill (a b c : ℕ)
      (ha : a ∈ p) (hb : b ∈ p) (hc : c ∈ p)
      (ax : a ∉ S x) (by' : b ∉ S y) (cz : c ∉ S z)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
      (xy : a ∉ S y ∨ b ∉ S x)
      (xz : a ∉ S z ∨ c ∉ S x)
      (yz : b ∉ S z ∨ c ∉ S y) :
      ∃ f, Fits p N S f := by
    refine ⟨fun i => if i = x then a else
      if i = y then b else c, ?_⟩
    intro i hi j hj
    simp only [e, mem_insert, mem_singleton] at hi hj
    rcases hi with rfl | rfl | rfl <;>
      rcases hj with rfl | rfl | rfl <;>
      simp [hxy.symm, hxz.symm, hyz.symm] <;> grind
  by_cases free : ∃ c ∈ p, c ∉ S x ∧ c ∉ S y ∧ c ∉ S z
  · obtain ⟨c, hc, cx, cy, cz⟩ := free
    obtain ⟨a, ha, ha'⟩ :=
      fresh (p := p) (q := insert c (S x ∪ S y)) (by
        have h := card_insert_le c (S x ∪ S y)
        omega)
    obtain ⟨b, hb, hb'⟩ :=
      fresh (p := p) (q := insert a (insert c (S y))) (by
        have h₁ := card_insert_le c (S y)
        have h₂ := card_insert_le a (insert c (S y))
        omega)
    simp only [mem_insert, mem_union, not_or] at ha' hb'
    have ab : a ≠ b := fun h => hb'.1 h.symm
    exact fill a b c ha hb hc ha'.2.1 hb'.2.2 cz
      ab ha'.1 hb'.2.1 (.inl ha'.2.2) (.inr cx) (.inr cy)
  · have pair (A B : Finset ℕ)
        (hA : A.card ≤ 2) (hB : B.card ≤ 2) :
        ∃ a ∈ p, a ∉ A ∧ a ∉ B := by
      obtain ⟨a, ha, h⟩ :=
        fresh (p := p) (q := A ∪ B) (by
          have hu := card_union_le A B
          omega)
      exact ⟨a, ha, fun m => h (mem_union.mpr (.inl m)),
        fun m => h (mem_union.mpr (.inr m))⟩
    obtain ⟨a, ha, ax, ay⟩ := pair (S x) (S y) hx hy
    obtain ⟨b, hb, by', bz⟩ := pair (S y) (S z) hy hz
    obtain ⟨c, hc, cz, cx⟩ := pair (S z) (S x) hz hx
    have ab : a ≠ b := by
      intro h
      subst b
      exact free ⟨a, ha, ax, ay, bz⟩
    have ac : a ≠ c := by
      intro h
      subst c
      exact free ⟨a, ha, ax, ay, cz⟩
    have bc : b ≠ c := by
      intro h
      subst c
      exact free ⟨b, hb, cx, by', bz⟩
    exact fill a b c ha hb hc ax by' cz ab ac bc
      (.inl ay) (.inr cx) (.inl bz)

/-- Both palette bounds supply every required star. -/
lemma supply (d k : ℕ)
    (ok : (d ≤ 3 ∧ k = d + 2) ∨ k = bound d) :
    Supply V d k := by
  intro N S hn hs
  by_cases special : d = 3 ∧ k = 5 ∧ N.card = 3
  · obtain ⟨rfl, rfl, h3⟩ := special
    apply three (range 5) N S (card_range _) h3
    intro i hi
    obtain ⟨h₁, h₂⟩ := hs i hi
    exact ⟨by omega, h₂⟩
  have cap : N.card ≤ k ∧
      (N.Nonempty → N.card * (d - 1) < k) := by
    rcases ok with ⟨hd, rfl⟩ | rfl
    · refine ⟨by omega, fun _ => ?_⟩
      have casesD : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
      rcases casesD with rfl | rfl | rfl | rfl <;>
        simp at special ⊢ <;> omega
    · by_cases hd : d = 0
      · subst d
        have h0 : N.card = 0 := by omega
        refine ⟨by simp [h0], ?_⟩
        intro ht
        have ht' := card_pos.mpr ht
        omega
      · simp only [bound, ite_eq_right hd]
        have hmul := Nat.mul_le_mul_right (d - 1) hn
        have low : d ≤ d * (d - 1) + 1 := by
          by_cases h1 : d = 1
          · omega
          have h := Nat.mul_le_mul_left d
            (show 1 ≤ d - 1 by omega)
          rw [Nat.mul_one] at h
          omega
        exact ⟨by omega, fun _ => by omega⟩
  apply greedy (range k) N S (d - 1)
  · intro i hi
    have h := (hs i hi).1
    omega
  · simpa only [card_range] using cap.1
  · simpa only [card_range] using cap.2

/-- Extend the colouring and exclude every new two-colour core. -/
lemma addStar {G : SimpleGraph V} [DecidableRel G.Adj]
    {s : Finset V} {v : V} {k : ℕ} {c : V → V → ℕ}
    (hc : Valid G s k c) {g : V → ℕ}
    (hg : Fits (range k) (s.filter (G.Adj v))
      (fun x => (s.filter (G.Adj x)).image (c x)) g) :
    ∃ F, Valid G (insert v s) k F := by
  let N := s.filter (G.Adj v)
  let S : V → Finset ℕ :=
    fun x => (s.filter (G.Adj x)).image (c x)
  change Fits (range k) N S g at hg
  let F : V → V → ℕ := fun x y =>
    if x = v then g y else if y = v then g x else c x y
  have atV (x : V) : F v x = g x := by simp [F]
  have toV (x : V) : F x v = g x := by
    by_cases h : x = v
    · subst x
      exact atV v
    · simp [F, h]
  have same {x y : V} (hx : x ≠ v) (hy : y ≠ v) :
      F x y = c x y := by simp [F, hx, hy]
  have old {x : V} (hx : x ∈ insert v s) (e : x ≠ v) :
      x ∈ s := (mem_insert.mp hx).resolve_left e
  have near {x : V} (hx : x ∈ insert v s) (e : G.Adj v x) :
      x ∈ N := mem_filter.mpr ⟨old hx e.ne.symm, e⟩
  have clash {x y : V} (hx : x ∈ insert v s)
      (e : G.Adj v x) (hy : y ∈ s) (exy : G.Adj x y) :
      g x ≠ c x y := by
    intro eq
    have m : g x ∈ S x :=
      mem_image.mpr ⟨y, mem_filter.mpr ⟨hy, exy⟩, eq.symm⟩
    exact (hg x (near hx e) x (near hx e)).2.2.elim
      (fun h => h m) (fun h => h m)
  have pr : ∀ x ∈ insert v s, ∀ y ∈ insert v s,
      ∀ z ∈ insert v s, G.Adj x y → G.Adj x z →
      F x y = F x z → y = z := by
    intro x hx y hy z hz exy exz eq
    by_cases ex : x = v
    · subst x
      simp only [atV] at eq
      exact (hg y (near hy exy) z (near hz exz)).2.1 eq
    by_cases ey : y = v
    · subst y
      by_cases ez : z = v
      · exact ez.symm
      rw [toV, same ex ez] at eq
      exact (clash hx exy.symm (old hz ez) exz eq).elim
    by_cases ez : z = v
    · subst z
      rw [same ex ey, toV] at eq
      exact (clash hx exz.symm (old hy ey) exy eq.symm).elim
    rw [same ex ey, same ex ez] at eq
    exact hc.proper x (old hx ex) y (old hy ey)
      z (old hz ez) exy exz eq
  refine ⟨F, ?_, ?_, pr, ?_⟩
  · intro x y
    by_cases ex : x = v
    · subst x
      exact (atV y).trans (toV y).symm
    by_cases ey : y = v
    · subst y
      exact (toV x).trans (atV x).symm
    rw [same ex ey, same ey ex]
    exact hc.symm x y
  · intro x hx y hy e
    by_cases ex : x = v
    · subst x
      rw [atV]
      exact mem_range.mp (hg y (near hy e) y (near hy e)).1
    by_cases ey : y = v
    · subst y
      rw [toV]
      exact mem_range.mp (hg x (near hx e.symm) x (near hx e.symm)).1
    rw [same ex ey]
    exact hc.palette x (old hx ex) y (old hy ey) e
  · intro T ht sub a b cyc
    by_cases hv : v ∈ T
    · obtain ⟨x, hx, y, hy, hxy, evx, evy, cx, cy⟩ := cyc v hv
      simp only [atV] at cx cy
      have hnx := near (sub x hx) evx
      have hny := near (sub y hy) evy
      have diff : g x ≠ g y :=
        fun e => hxy ((hg x hnx y hny).2.1 e)
      have hit (r : V) (hr : r ∈ T) (er : G.Adj v r)
          (d : ℕ) (hd : d = a ∨ d = b) (hne : d ≠ g r) :
          d ∈ S r := by
        obtain ⟨u, hu, w, hw, huw, eru, erw, cu, cw⟩ := cyc r hr
        have neq : F r u ≠ F r w := fun e =>
          huw (pr r (sub r hr) u (sub u hu) w (sub w hw) eru erw e)
        have alt : F r u = d ∨ F r w = d := by
          rcases cu with eu | eu <;> rcases cw with ew | ew
          · exact (neq (eu.trans ew.symm)).elim
          · exact hd.elim
              (fun e => .inl (eu.trans e.symm))
              (fun e => .inr (ew.trans e.symm))
          · exact hd.elim
              (fun e => .inr (ew.trans e.symm))
              (fun e => .inl (eu.trans e.symm))
          · exact (neq (eu.trans ew.symm)).elim
        have get (z : V) (hz : z ∈ T) (erz : G.Adj r z)
            (eq : F r z = d) : d ∈ S r := by
          have ez : z ≠ v := by
            intro h
            subst z
            exact hne (eq.symm.trans (toV r))
          exact mem_image.mpr
            ⟨z, mem_filter.mpr ⟨old (sub z hz) ez, erz⟩,
              (same er.ne.symm ez).symm.trans eq⟩
        exact alt.elim (get u hu eru) (get w hw erw)
      exact (hg x hnx y hny).2.2.elim
        (fun h => h (hit y hy evy (g x) cx diff))
        (fun h => h (hit x hx evx (g y) cy diff.symm))
    · have out (x : V) (hx : x ∈ T) : x ≠ v :=
        fun e => hv (e ▸ hx)
      apply hc.forest T ht (fun x hx => old (sub x hx) (out x hx)) a b
      intro x hx
      obtain ⟨u, hu, w, hw, huw, eu, ew, cu, cw⟩ := cyc x hx
      rw [same (out x hx) (out u hu)] at cu
      rw [same (out x hx) (out w hw)] at cw
      exact ⟨u, hu, w, hw, huw, eu, ew, cu, cw⟩

variable [Fintype V]

/-- Induction over arbitrary finite vertex subsets. -/
lemma paint (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hsupply : Supply V G.maxDegree k) :
    Colorable G k := by
  have count (x : V) (T : Finset V)
      (h : ∀ y ∈ T, G.Adj x y) : T.card ≤ G.maxDegree := by
    calc
      T.card ≤ (G.neighborFinset x).card := by
        apply card_le_card
        intro y hy
        simpa only [SimpleGraph.mem_neighborFinset] using h y hy
      _ = G.degree x := by simp
      _ ≤ G.maxDegree := by apply SimpleGraph.degree_le_maxDegree
  suffices aux : ∀ s : Finset V, ∃ c, Valid G s k c from aux univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ _ => 0, fun _ _ => rfl, by simp, by simp, ?_⟩
    intro T ht sub _ _ _
    obtain ⟨x, hx⟩ := ht
    exact (Finset.notMem_empty x) (sub x hx)
  | @insert v s hv ih =>
    obtain ⟨c, hc⟩ := ih
    let N := s.filter (G.Adj v)
    let S : V → Finset ℕ := fun x => (s.filter (G.Adj x)).image (c x)
    have hn : N.card ≤ G.maxDegree :=
      count v N (fun _ h => (mem_filter.mp h).2)
    have hs : ∀ x ∈ N,
        (S x).card < G.maxDegree ∧ S x ⊆ range k := by
      intro x hx
      obtain ⟨hxs, evx⟩ := mem_filter.mp hx
      constructor
      · have hT : (insert v (s.filter (G.Adj x))).card ≤ G.maxDegree := by
          apply count x
          intro y hy
          rcases mem_insert.mp hy with e | hy
          · subst y
            exact evx.symm
          · exact (mem_filter.mp hy).2
        have hv' : v ∉ s.filter (G.Adj x) :=
          fun h => hv (mem_filter.mp h).1
        rw [card_insert_of_notMem hv'] at hT
        have hle : (S x).card ≤ (s.filter (G.Adj x)).card :=
          card_image_le
        omega
      · intro a ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
        obtain ⟨hys, exy⟩ := mem_filter.mp hy
        exact mem_range.mpr (hc.palette x hxs y hys exy)
    obtain ⟨g, hg⟩ := hsupply N S hn hs
    exact addStar (v := v) (g := g) hc hg

/-- Both upper bounds, including graphs of maximum degree zero. -/
theorem matboy (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.maxDegree ≤ 3 → Colorable G (G.maxDegree + 2)) ∧
    Colorable G (bound G.maxDegree) ∧
    bound G.maxDegree ≤ 2 * G.maxDegree ^ 2 := by
  constructor
  · intro hd
    exact paint G (supply G.maxDegree (G.maxDegree + 2)
      (.inl ⟨hd, rfl⟩))
  refine ⟨paint G (supply G.maxDegree (bound G.maxDegree)
    (.inr rfl)), ?_⟩
  generalize G.maxDegree = d
  by_cases hd : d = 0
  · simp [bound, hd]
  · rw [bound, ite_eq_right hd, pow_two]
    have h := Nat.mul_add d (d - 1) 1
    rw [show d - 1 + 1 = d by omega, Nat.mul_one] at h
    omega

/-- Lower bound for nonempty d-regular graphs with d ≥ 2. -/
theorem regular_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    {d k : ℕ} (hne : Nonempty V) (hd : 2 ≤ d)
    (hr : ∀ x, G.degree x = d) (h : Colorable G k) :
    d + 1 ≤ k := by
  obtain ⟨c, hc⟩ := h
  by_contra hk
  have hkd : k ≤ d := by omega
  have full (x : V) (i : ℕ) (hi : i < d) :
      ∃ y, G.Adj x y ∧ c x y = i := by
    have adj {y : V} (hy : y ∈ G.neighborFinset x) :
        G.Adj x y := by
      simpa only [SimpleGraph.mem_neighborFinset] using hy
    have inj : Set.InjOn (c x) (↑(G.neighborFinset x) : Set V) := by
      intro y hy z hz e
      exact hc.proper x (mem_univ _) y (mem_univ _)
        z (mem_univ _) (adj hy) (adj hz) e
    have eq : (G.neighborFinset x).image (c x) = range d := by
      apply eq_of_subset_of_card_le
      · intro a ha
        obtain ⟨y, hy, rfl⟩ := mem_image.mp ha
        exact mem_range.mpr (lt_of_lt_of_le
          (hc.palette x (mem_univ _) y (mem_univ _) (adj hy)) hkd)
      · apply le_of_eq
        rw [card_range, card_image_of_injOn inj,
          SimpleGraph.card_neighborFinset_eq_degree, hr x]
    have m : i ∈ (G.neighborFinset x).image (c x) := by
      rw [eq]
      exact mem_range.mpr hi
    obtain ⟨y, hy, e⟩ := mem_image.mp m
    exact ⟨y, adj hy, e⟩
  obtain ⟨v⟩ := hne
  apply hc.forest Set.univ ⟨v, Set.mem_univ _⟩
    (fun x _ => mem_univ x) 0 1
  intro x _
  obtain ⟨y, ey, cy⟩ := full x 0 (by omega)
  obtain ⟨z, ez, cz⟩ := full x 1 (by omega)
  have hyz : y ≠ z := by
    intro e
    subst z
    omega
  exact ⟨y, Set.mem_univ _, z, Set.mem_univ _,
    hyz, ey, ez, .inl cy, .inr cz⟩

end Matboy
