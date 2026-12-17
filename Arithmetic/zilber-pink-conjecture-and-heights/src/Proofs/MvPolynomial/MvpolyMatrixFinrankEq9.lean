import Proofs.MvPolynomial.MvpolyPolyMatrix5
import Proofs.MvPolynomial.MvpolyPolyMatrixEq4
import Proofs.Polynomial.PolyRingHomAlgHom5

set_option autoImplicit false
noncomputable section
namespace aux_sym_3620.U.aux_sym_4376
open aux_sym_9078 Matrix MvPolynomial aux_sym_5125
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g j M : ℕ}

theorem aux_sym_226 {κ : Type} {P : MvPolynomial κ ℂ} {k : ℕ} (hP : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) :
    eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    ← hP.degree_eq_sum_deg_support hm]
  ring

theorem aeval_lem_50 {σ τ : Type} (x : τ → ℂ) (f : σ → MvPolynomial τ ℂ) (P : MvPolynomial σ ℂ) :
    eval x (aeval f P) = eval (fun i => eval x (f i)) P := eval₂Hom_bind₁ _ _ _ _

theorem aux_sym_840 {A : Type} {X W : Set A} {𝓕 : Set (A → ℂ)} (h : F.aux_sym_223 X 𝓕 W) : W ⊆ X := by
  obtain ⟨T, -, rfl⟩ := h
  exact fun _ a => a.1

theorem aux_le_lem_110 (f : aux_sym_4831) (lv : AuxNs34 g M) {W : Set (aux_sym_3628 g)} (hW : Sub M W) {K : Set ℂ} {w : ℕ} {ω : ℝ}
    (h : mvpolyComplexDef_10 K M w ω W) : aux_sym_3558 M W ≤ w := by
  have aux_sym_5355 := f.fld_1549 g M _ lv.1
  obtain ⟨τ, hτ⟩ := hW.2.1
  obtain ⟨c₀, h0⟩ := Function.ne_iff.1 (aux_sym_5355.ne τ (aux_sym_840 hW.1 hτ))
  have e : aux_sym_3558 M W = _ := (f.fld_1818 _ _ _ _ _ aux_sym_5355).2 W c₀ hW ⟨τ, hτ, h0⟩
  by_contra k
  obtain ⟨i, hi⟩ := ((f.fld_917 _ _ (((f.fld_710 _ _ _ _ _ aux_sym_5355).2 c₀).1 W hW ⟨τ, hτ, h0⟩).1).1 (w + 1)).1 (by omega)
  obtain ⟨-, P, -, P0, ⟨⟨n, -, hn⟩, -⟩, z⟩ := h (Fin.cons c₀ i)
  have ev : ∀ x : Fin (w + 2) → ℂ, x 0 ≠ 0 → eval (fun a => x a.succ / x 0)
      (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) = (x 0)⁻¹ ^ n * eval x P := fun x x0 => by
    rw [aeval_lem_50, ← aux_sym_226 hn]
    congr 2
    funext a
    refine Fin.cases ?_ (fun a => ?_) a
    · simp [x0]
    · simp [div_eq_inv_mul]
  have aux_sym_9284 := hi (aeval (Fin.cons 1 X : Fin (w + 2) → MvPolynomial (Fin (w + 1)) ℂ) P) (by
    rw [F.aux_sym_3151, mem_vanishingIdeal_iff]
    rintro _ ⟨σ, ⟨a, b⟩, rfl⟩
    rw [aeval_eq_eval, eval_rename]
    exact (ev (aux_sym_9136 M σ ∘ Fin.cons c₀ i) b).trans (by rw [z σ a, mul_zero]))
  refine mul_ne_zero (X_ne_zero (0 : Fin (w + 2))) P0 (MvPolynomial.funext fun x => ?_)
  rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
  intro x0
  have := ev x x0
  rw [aux_sym_9284, map_zero] at this
  exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (inv_ne_zero x0))

theorem coeff_mem_of_mvpoly_complex_lem {σ τ : Type} (c : σ → τ) {P : MvPolynomial σ ℂ} (h : ∀ m, P.coeff m ∈ aux_sym_3382) (m) :
    (rename c P).coeff m ∈ aux_sym_3382 := by
  choose q hq using h
  have : P = MvPolynomial.map (Rat.castHom ℂ) (∑ m ∈ P.support, monomial m (q m)) := by simp [map_monomial, hq]
  rw [this, ← map_rename, coeff_map]
  exact ⟨_, rfl⟩

theorem aux_sym_2698 {α : Type} {V : Set α} {τ : Fin j → α} (h : ∀ i, τ i ∈ V) (i : Fin j) {x : α} (hx : x ∈ V) (l : Fin j) :
    Function.update τ i x l ∈ V := by
  rw [Function.update_apply]
  split_ifs
  exacts [hx, h l]

theorem aux_decl_659 (aux_sym_7739 : AuxNs4059) {P : MvPolynomial (aux_sym_6119 (j * g) M) ℂ} {k : ℕ} (hP : P.IsHomogeneous k) {τ : Fin j → aux_sym_3628 g}
    (h : ∀ i, τ i ∈ aux_sym_5808 g) (i : Fin j) : ∃ Q : MvPolynomial (aux_sym_6119 g M) ℂ, Q.IsHomogeneous k ∧
      ∀ x ∈ aux_sym_5808 g, eval (aux_sym_9136 M x) Q = eval (aux_sym_9136 M (aux_sym_3452 (Function.update τ i x))) P := by
  refine ⟨aeval (fun c => C (∏ l ∈ Finset.univ.erase i, aux_sym_9136 M (τ l) (c ∘ Sum.map (aux_sym_120 l) (aux_sym_120 l))) *
    X (c ∘ Sum.map (aux_sym_120 i) (aux_sym_120 i))) P, by
      simpa only [one_mul] using hP.aeval _ fun c => isHomogeneous_C_mul_X _ _, fun x hx => ?_⟩
  rw [aeval_lem_50]
  congr 2
  funext c
  rw [((aux_sym_7739 g j).1 _ (aux_sym_2698 h i hx)).2, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self, map_mul,
    eval_C, eval_X]
  exact congrArg (· * _) (Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)])

theorem both {V : Set (aux_sym_3628 g)} (hV : Sub M V) {P Q : MvPolynomial (aux_sym_6119 g M) ℂ} {k l : ℕ} (hP : P.IsHomogeneous k)
    (hQ : Q.IsHomogeneous l) {a b : aux_sym_3628 g} (ha : a ∈ V) (hb : b ∈ V) (pa : eval (aux_sym_9136 M a) P ≠ 0)
    (aux_sym_5581 : eval (aux_sym_9136 M b) Q ≠ 0) : ∃ x ∈ V, eval (aux_sym_9136 M x) P ≠ 0 ∧ eval (aux_sym_9136 M x) Q ≠ 0 := by
  have cl : ∀ {P : MvPolynomial (aux_sym_6119 g M) ℂ} {k : ℕ}, P.IsHomogeneous k →
      aux_sym_223 (complexDef_327 M) {τ ∈ aux_sym_5808 g | eval (aux_sym_9136 M τ) P = 0} := fun {P k} h =>
    ⟨{fun τ => eval (aux_sym_9136 M τ) P}, Set.singleton_subset_iff.2 ⟨k, P, h, fun _ => trivial, rfl⟩, by simp⟩
  by_contra hn
  rcases hV.2.2 _ _ (cl hP) (cl hQ) (fun x hx => by
    by_cases e : eval (aux_sym_9136 M x) P = 0
    · exact Or.inl ⟨aux_sym_840 hV.1 hx, e⟩
    · exact Or.inr ⟨aux_sym_840 hV.1 hx, by_contra fun e' => hn ⟨x, hx, e, e'⟩⟩) with h | h
  exacts [pa (h ha).2, aux_sym_5581 (h hb).2]

def aux_sym_1148 (V : Set (aux_sym_3628 g)) (P : MvPolynomial (aux_sym_6119 (j * g) M) ℂ) : Prop :=
  ∃ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ V) ∧ eval (aux_sym_9136 M (aux_sym_3452 τ)) P ≠ 0

theorem aux_sym_1148.mul (aux_sym_7739 : AuxNs4059) {V : Set (aux_sym_3628 g)} (hV : Sub M V) {P Q : MvPolynomial (aux_sym_6119 (j * g) M) ℂ} {k l : ℕ}
    (hP : P.IsHomogeneous k) (hQ : Q.IsHomogeneous l) (p : aux_sym_1148 V P) (q : aux_sym_1148 V Q) : aux_sym_1148 V (P * Q) := by
  have key : ∀ s : Finset (Fin j), ∃ a b : Fin j → aux_sym_3628 g, (∀ i, a i ∈ V) ∧ (∀ i, b i ∈ V) ∧
      eval (aux_sym_9136 M (aux_sym_3452 a)) P ≠ 0 ∧ eval (aux_sym_9136 M (aux_sym_3452 b)) Q ≠ 0 ∧ ∀ i ∈ s, a i = b i := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := p
      obtain ⟨b, aux_sym_8407, aux_sym_6691⟩ := q
      exact ⟨a, b, a1, aux_sym_8407, a2, aux_sym_6691, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, b, a1, aux_sym_8407, a2, aux_sym_6691, e⟩ := ih
      obtain ⟨P', p1, p2⟩ := aux_decl_659 aux_sym_7739 hP (fun i => aux_sym_840 hV.1 (a1 i)) i
      obtain ⟨Q', aux_sym_1323, aux_sym_1492⟩ := aux_decl_659 aux_sym_7739 hQ (fun i => aux_sym_840 hV.1 (aux_sym_8407 i)) i
      obtain ⟨x, hx, x1, aux_sym_9368⟩ := both hV p1 aux_sym_1323 (a1 i) (aux_sym_8407 i)
        (by rwa [p2 _ (aux_sym_840 hV.1 (a1 i)), Function.update_eq_self])
        (by rwa [aux_sym_1492 _ (aux_sym_840 hV.1 (aux_sym_8407 i)), Function.update_eq_self])
      refine ⟨_, _, aux_sym_2698 a1 i hx, aux_sym_2698 aux_sym_8407 i hx, p2 x (aux_sym_840 hV.1 hx) ▸ x1, aux_sym_1492 x (aux_sym_840 hV.1 hx) ▸ aux_sym_9368, fun l hl => ?_⟩
      simp only [Function.update_apply]
      split_ifs with h
      exacts [rfl, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, b, a1, -, a2, aux_sym_6691, e⟩ := key Finset.univ
  obtain rfl : a = b := funext fun i => e i (Finset.mem_univ i)
  exact ⟨a, a1, by rw [map_mul]; exact mul_ne_zero a2 aux_sym_6691⟩

theorem aux_lem_25523 (aux_sym_7739 : AuxNs4059) {V : Set (aux_sym_3628 g)} (hV : Sub M V) (D : ℕ) (t : Finset (Set (aux_sym_3628 (j * g))))
    (h : ∀ W ∈ t, ∃ P, AuxNs781 Set.univ D P ∧ aux_sym_1148 V P ∧ ∀ T ∈ W, eval (aux_sym_9136 M T) P = 0) :
    ∃ (Θ : MvPolynomial (aux_sym_6119 (j * g) M) ℂ) (k : ℕ), k ≤ t.card * D ∧ Θ.IsHomogeneous k ∧ aux_sym_1148 V Θ ∧
      ∀ W ∈ t, ∀ T ∈ W, eval (aux_sym_9136 M T) Θ = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    obtain ⟨x, hx⟩ := hV.2.1
    exact ⟨1, 0, Nat.zero_le _, isHomogeneous_one _ _, ⟨fun _ => x, fun _ => hx, by simp⟩, by simp⟩
  | insert W t hW ih =>
    obtain ⟨Θ, k, a1, a2, a3, aux_sym_6438⟩ := ih fun W' m => h W' (Finset.mem_insert_of_mem m)
    obtain ⟨P, ⟨⟨l, aux_sym_8407, aux_sym_6691⟩, -⟩, aux_sym_5404, aux_sym_9087⟩ := h W (Finset.mem_insert_self _ _)
    refine ⟨Θ * P, k + l, by rw [Finset.card_insert_of_notMem hW, add_mul, one_mul]; omega, a2.mul aux_sym_6691,
      a3.mul aux_sym_7739 hV a2 aux_sym_6691 aux_sym_5404, fun W' m T hT => ?_⟩
    rw [map_mul]
    rcases Finset.mem_insert.1 m with rfl | m
    · rw [aux_sym_9087 T hT, mul_zero]
    · rw [aux_sym_6438 W' m T hT, zero_mul]

theorem of_mvpoly_complex_lem_65 (aux_sym_7739 : AuxNs4059) {V : Set (aux_sym_3628 g)} (hV : Sub M V) {Θ : MvPolynomial (aux_sym_6119 (j * g) M) ℂ} {k D : ℕ} (hk : k ≤ D)
    (hΘ : Θ.IsHomogeneous k) (nz : aux_sym_1148 V Θ) (z : ∀ W : Fin j → Set (aux_sym_3628 g), (∀ i, Sub M (W i) ∧ W i ⊆ V ∧
      aux_sym_3724 M (W i) < aux_sym_3724 M V) → ∀ τ : Fin j → aux_sym_3628 g, (∀ i, τ i ∈ W i) → eval (aux_sym_9136 M (aux_sym_3452 τ)) Θ = 0) : AuxNs4005 M D V := by
  by_contra hn
  have key : ∀ s : Finset (Fin j), ∃ a : Fin j → aux_sym_3628 g, (∀ i, a i ∈ V) ∧ eval (aux_sym_9136 M (aux_sym_3452 a)) Θ ≠ 0 ∧
      ∀ i ∈ s, ∃ W, (Sub M W ∧ W ⊆ V ∧ aux_sym_3724 M W < aux_sym_3724 M V) ∧ a i ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨a, a1, a2⟩ := nz
      exact ⟨a, a1, a2, by simp⟩
    | insert i s _ ih =>
      obtain ⟨a, a1, a2, e⟩ := ih
      obtain ⟨Q, aux_sym_1323, aux_sym_1492⟩ := aux_decl_659 aux_sym_7739 hΘ (fun i => aux_sym_840 hV.1 (a1 i)) i
      by_contra hc
      refine hn ⟨Q, ⟨⟨k, hk, aux_sym_1323⟩, fun _ => trivial⟩, ⟨a i, a1 i, by
        rwa [aux_sym_1492 _ (aux_sym_840 hV.1 (a1 i)), Function.update_eq_self]⟩, fun W aux_sym_3055 aux_sym_2416 aux_sym_9490 x hx => by_contra fun x0 =>
          hc ⟨_, aux_sym_2698 a1 i (aux_sym_2416 hx), aux_sym_1492 x (aux_sym_840 hV.1 (aux_sym_2416 hx)) ▸ x0, fun l hl => ?_⟩⟩
      rw [Function.update_apply]
      split_ifs with h
      exacts [⟨W, ⟨aux_sym_3055, aux_sym_2416, aux_sym_9490⟩, hx⟩, e l ((Finset.mem_insert.1 hl).resolve_left h)]
  obtain ⟨a, -, a2, e⟩ := key Finset.univ
  choose W aux_sym_3055 aux_sym_2416 using fun i => e i (Finset.mem_univ i)
  exact a2 (z W aux_sym_3055 a aux_sym_2416)

theorem aux_le_lem_9893 (f : aux_sym_4831) (lv : AuxNs34 g M) {Z P : Set (aux_sym_3628 g)} {b : ℕ} (hb : ∀ W, Sub M W → W ⊆ Z → aux_sym_3558 M W ≤ b)
    (hP : Sub M P) (s : P ⊆ Z) : ∃ W, aux_sym_4123 M Z W ∧ P ⊆ W ∧ aux_sym_3724 M W ≤ aux_sym_3724 M P := by
  have n1 := (f.fld_1254 _ _ _ (f.fld_1818 _ _ _ _ _ (f.fld_1549 g M _ lv.1)).1).2.2.2.2
  have aux_sym_2926 : BddAbove {n | ∃ W, (Sub M W ∧ W ⊆ Z ∧ P ⊆ W ∧ aux_sym_3724 M W ≤ aux_sym_3724 M P) ∧ aux_sym_3558 M W = n} :=
    ⟨b, by rintro _ ⟨W, w, rfl⟩; exact hb W w.1 w.2.1⟩
  obtain ⟨W, w, e⟩ := Nat.sSup_mem (by exact ⟨_, P, ⟨hP, s, subset_rfl, le_rfl⟩, rfl⟩) aux_sym_2926
  refine ⟨W, ⟨w.1, w.2.1, fun W' a b c => lt_of_not_ge fun d => ?_⟩, w.2.2⟩
  have h1 : aux_sym_3558 M W < aux_sym_3558 M W' := (n1 W w.1).2 W' a b
  have h2 := le_csSup aux_sym_2926 ⟨W', ⟨a, c, w.2.2.1.trans b.1, d.trans w.2.2.2⟩, rfl⟩
  omega

theorem eq_of_subfield_complex_lem_4 (f : aux_sym_4831) (lv : AuxNs34 g M) {K : Subfield ℂ} (hK : IsAlgClosed K) {p : aux_sym_3628 g} (hp : p ∈ aux_sym_5808 g) :
    Sub M (F.aux_decl_367 (aux_sym_5808 g) (aux_sym_9136 M) K p) ∧ F.aux_decl_367 (aux_sym_5808 g) (aux_sym_9136 M) K p ⊆ aux_sym_3023 M p ∧
      ∀ W, p ∈ W → W ⊆ F.aux_decl_367 (aux_sym_5808 g) (aux_sym_9136 M) K p → aux_sym_3724 M W = sd p - aux_sym_3558 M W := by
  have aux_sym_5355 := f.fld_1549 g M _ lv.1
  have sp := f.fld_438 g M _ lv.1 lv.2
  obtain ⟨a, b⟩ := (f.fld_2746 _ _ _ _ _ _ _ _ _ aux_sym_5355 sp).2.1 K hK p hp
  refine ⟨((f.fld_1557 _ _ _ _ _ aux_sym_5355).2 (sp.sub _ sp.top).2 K hK p hp).1, a, fun W x y => ?_⟩
  rw [← ((f.fld_2350 g M _ lv.1).2.2 p hp).2.1]
  exact b W x y

theorem aux_le_lem_6804 (f : aux_sym_4831) (lv : AuxNs34 g M) {W : Set (aux_sym_3628 g)} (hW : Sub M W) {p : aux_sym_3628 g} (hp : p ∈ W) :
    (sd p : ℤ) - aux_sym_3558 M W ≤ aux_sym_3724 M W := by
  have aux_sym_5355 := f.fld_1549 g M _ lv.1
  obtain ⟨a, b, -⟩ := (f.fld_2350 g M _ lv.1).2.2 p (aux_sym_840 hW.1 hp)
  obtain ⟨S, s1, s2, aux_sym_7098⟩ := Nat.sInf_mem (s := {n | ∃ S, AuxNs5216 (aux_sym_472 g M) S ∧ W ⊆ S ∧ dim (complexDef_327 M) S = n})
    ⟨_, _, (f.fld_438 g M _ lv.1 lv.2).top, aux_sym_840 hW.1, rfl⟩
  have : aux_sym_3558 M (aux_sym_3023 M p) ≤ aux_sym_3558 M S := (f.fld_1254 _ _ _ (f.fld_1818 _ _ _ _ _ aux_sym_5355).1).2.2.2.1 _ _ (a.2 ⟨s1, s2 hp⟩)
  rw [aux_sym_3724, aux_sym_3781, ← aux_sym_7098, ← b]
  exact sub_le_sub_right (Nat.cast_le.2 this) _

theorem aux_sym_2944 (f : aux_sym_4831) (alg : auxDef_11124) (lv : AuxNs34 g M) {V : Set (aux_sym_3628 g)} {𝔩 : Lie g} {τ₀ q : aux_sym_3628 g} (n : aux_sym_5787 𝔩 τ₀)
    (hV : V ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ₀)) (hq : q ∈ aux_sym_179 𝔩 τ₀) :
    aux_sym_3724 M V + aux_sym_3558 M V + Module.finrank ℂ ↥(slice 𝔩 q ⊓ slice (aux_decl_364 q) q) ≤ sd q + aux_sym_5355 𝔩 τ₀ := by
  obtain ⟨a1, a2, a3⟩ := (f.fld_700 g 𝔩 τ₀ n).2.1 q hq
  obtain ⟨𝔥, aux_sym_8407, aux_sym_6691, -, aux_sym_5404⟩ := (f.fld_2942 g q).2.2.1 𝔩 a1
  obtain ⟨c1, c2, -⟩ := (f.fld_2942 g q).2.1 𝔥 aux_sym_8407
  rw [a2, c2] at aux_sym_6691
  have := Nat.sInf_le (s := {n | ∃ S, AuxNs5216 (aux_sym_472 g M) S ∧ V ⊆ S ∧ dim (complexDef_327 M) S = n})
    ⟨_, ((f.fld_2350 g M _ lv.1).1 _).2 ⟨𝔥, q, aux_sym_8407, rfl⟩, fun x hx =>
      let ⟨γ, u, y, v, w⟩ := hV hx; ⟨γ, u, y, aux_sym_6691 v, w⟩, ((alg g M _ lv.1).1 𝔥 q c1).2⟩
  rw [aux_sym_3724, aux_sym_3781, sub_add_cancel]
  omega

theorem aux_lem_15213 (f : aux_sym_4831) (alg : auxDef_11124) : auxDef_10667 := by
  intro aux_sym_7739 up low gen cut g j M μ δ ω R V lv aux_sym_5988 hR hM hω hj hV aux_sym_3750 deg
  classical
  obtain ⟨K, K1, K2⟩ : ∃ K : Subfield ℂ, Countable K ∧ IsAlgClosed K := by
    haveI := aux_sym_4146.subfield_complex_of_finset_lem ∅
    exact ⟨_, aux_sym_4146.complex_of_subfield_lem_5 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)),
      aux_sym_4146.complex_of_subfield_lem _⟩
  have sV := aux_sym_840 hV.1
  obtain ⟨Z, aux_sym_5944⟩ : ∃ Z, Z = {T ∈ aux_sym_5808 (j * g) | ∀ P ∈ {P : MvPolynomial (aux_sym_6119 (j * g) M) ℂ | AuxNs781 aux_sym_3382 δ P ∧
    ∀ T ∈ aux_sym_3452 '' {τ : Fin j → aux_sym_3628 g | ∀ i, τ i ∈ V}, eval (aux_sym_9136 M T) P = 0}, eval (aux_sym_9136 M T) P = 0} := ⟨_, rfl⟩
  obtain ⟨aux_sym_9003, aux_sym_6212, aux_sym_2337⟩ := aux_sym_3750 Z ⟨_, fun P h => h.1, aux_sym_5944⟩
  have aux_sym_5989 : ∀ W, Sub M W → W ⊆ Z → aux_sym_3558 M W ≤ μ + j * aux_sym_3558 M V := fun W a b => aux_le_lem_110 f aux_sym_5988 a (K := aux_sym_3382) (ω := δ) fun c => by
    obtain ⟨e, P, e1, P0, ⟨⟨n, n1, aux_sym_6544⟩, cf⟩, z⟩ := deg c
    refine ⟨e, P, e1, P0, ⟨⟨n, n1, aux_sym_6544⟩, cf⟩, fun T hT => ?_⟩
    rw [← eval_rename]
    exact (aux_sym_5944.subset (b hT)).2 _ ⟨⟨⟨n, n1.trans (Nat.cast_le.1 e1), aux_sym_6544.rename_isHomogeneous⟩, coeff_mem_of_mvpoly_complex_lem c cf⟩,
      fun T' h => by rw [eval_rename]; exact z T' h⟩
  obtain ⟨x, hx⟩ := hV.2.1
  have ex : ∃ k, ∃ 𝔩 τ, aux_sym_5787 𝔩 τ ∧ V ⊆ aux_sym_1032 (aux_sym_472 g M) (aux_sym_179 𝔩 τ) ∧ aux_sym_5355 𝔩 τ = k := by
    obtain ⟨-, -, 𝔰, a, b, -⟩ := (f.fld_2942 g x).2.2.2 (sV hx)
    obtain ⟨c1, c2, -⟩ := (f.fld_2942 g x).2.1 𝔰 a
    exact ⟨_, 𝔰, x, c1, fun y hy => ⟨1, one_mem _, y, c2 ▸ b ▸ sV hy, (aux_eq_lem_2299 f.fld_1768 y).symm⟩, rfl⟩
  obtain ⟨𝔩, τ₀, n, hl, aux_sym_6527⟩ := Nat.find_spec ex
  obtain ⟨p₀, g1, g2, -⟩ := gen g j M (fun _ => V) K lv aux_sym_5988 K1 K2 fun _ => hV
  have lo := low g j M V p₀ _ lv hV (fun i => (g1 i).1) (fun h_step_24355 τ a b => Nat.find_min' ex ⟨h_step_24355, τ, a, b, rfl⟩)
    fun τ h => (eq_of_subfield_complex_lem_4 f aux_sym_5988 K2 ((aux_sym_7739 g j).1 p₀ fun i => sV (g1 i).1).1).2.1 (g2 τ h)
  rw [← aux_sym_6527] at lo
  obtain ⟨Θ, k, t1, t2, aux_sym_9222, aux_sym_8421⟩ := aux_lem_25523 aux_sym_7739 hV (E 1 R) (aux_sym_9003.toFinset.filter fun W => aux_sym_3452 p₀ ∉ W) fun W m => by
    obtain ⟨m1, aux_sym_1112⟩ := Finset.mem_filter.1 m
    have aux_sym_9946 := aux_sym_9003.mem_toFinset.1 m1
    obtain ⟨𝒢, c1, c2⟩ := cut _ M ω R W aux_sym_5988 hR hM hω aux_sym_9946.1 (aux_sym_2337 W aux_sym_9946)
    by_contra hc
    refine aux_sym_1112 (c2.superset ⟨((aux_sym_7739 g j).1 p₀ fun i => sV (g1 i).1).1, fun P hP => by_contra fun P0 =>
      hc ⟨P, c1 P hP, ⟨p₀, fun i => (g1 i).1, P0⟩, fun T hT => (c2.subset hT).2 P hP⟩⟩)
  refine of_mvpoly_complex_lem_65 aux_sym_7739 hV (t1.trans ?_) t2 aux_sym_9222 fun W hW τ hτ => ?_
  · have : (aux_sym_9003.toFinset.filter fun W => aux_sym_3452 p₀ ∉ W).card ≤ R :=
      (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ aux_sym_9003 ▸ aux_sym_6212).trans hω)
    exact aux_sym_302 (k := 1) hR ((Le.mul (Le.aux_decl_256 (aux_sym_8093 1 this)) (Le.aux_decl_256 le_rfl) : Le 1 _ _).mono)
  obtain ⟨p, h1, h2, h3⟩ := gen g j M W K lv aux_sym_5988 K1 K2 fun i => (hW i).1
  have aux_sym_1632 := fun i => (hW i).2.1 (h1 i).1
  have bp := ((aux_sym_7739 g j).1 p fun i => sV (aux_sym_1632 i)).1
  obtain ⟨d1, -, d2⟩ := eq_of_subfield_complex_lem_4 f aux_sym_5988 K2 bp
  obtain ⟨W', aux_sym_3055, aux_sym_2416, aux_sym_9490⟩ := aux_le_lem_9893 f aux_sym_5988 aux_sym_5989 d1 fun T hT => aux_sym_5944.superset ⟨hT.1, fun P ⟨⟨⟨n, _, aux_sym_6544⟩, cf⟩, z⟩ =>
    hT.2 _ ⟨n, P, aux_sym_6544, fun m => let ⟨q, e⟩ := cf m; e ▸ SubfieldClass.ratCast_mem K q, rfl⟩ (z _ ⟨p, aux_sym_1632, rfl⟩)⟩
  refine aux_sym_8421 W' (Finset.mem_filter.2 ⟨aux_sym_9003.mem_toFinset.2 aux_sym_3055, fun m => ?_⟩) _ (aux_sym_2416 (h2 τ hτ))
  choose γ _ q aux_sym_1323 aux_sym_1492 using fun i => hl (aux_sym_1632 i)
  obtain ⟨γ', hγ⟩ := (aux_sym_7739 g j).2.2 γ
  have e1 : sd (aux_sym_3452 p) = sd (aux_sym_3452 q) := by
    rw [funext aux_sym_1492, ← hγ q fun i => (aux_sym_1323 i).1]
    exact aux_lem_13846 f.fld_1768 f.fld_2676 γ' ((aux_sym_7739 g j).1 q fun i => (aux_sym_1323 i).1).1
  have u := up g j 𝔩 τ₀ q n aux_sym_1323
  have s1 : ∑ i, (Module.finrank ℂ ↥(slice 𝔩 (q i) ⊓ slice (aux_decl_364 (q i)) (q i)) + (aux_sym_3558 M V + 1)) ≤
      ∑ i, (aux_sym_3558 M (W i) + aux_sym_5355 𝔩 τ₀) := Finset.sum_le_sum fun i _ => by
    have a := aux_sym_2944 f alg lv n hl (aux_sym_1323 i)
    have b := (eq_of_subfield_complex_lem_4 f lv K2 (sV (aux_sym_1632 i))).2.2 _ (h1 i).1 (h1 i).2
    have c := (hW i).2.2
    have d : sd (p i) = sd (q i) := by rw [aux_sym_1492 i]; exact aux_lem_13846 f.fld_1768 f.fld_2676 _ (aux_sym_1323 i).1
    omega
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at s1
  have a := aux_le_lem_6804 f aux_sym_5988 aux_sym_3055.1 m
  have b := aux_sym_5989 W' aux_sym_3055.1 aux_sym_3055.2.1
  have c := d2 _ (by exact ⟨bp, fun _ _ h => h⟩) subset_rfl
  omega

end aux_sym_3620.U.aux_sym_4376
