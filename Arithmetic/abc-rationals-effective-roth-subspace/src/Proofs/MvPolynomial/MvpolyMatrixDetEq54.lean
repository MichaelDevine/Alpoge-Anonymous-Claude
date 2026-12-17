import Proofs.MvPolynomial.MvpolyMatrixDet176

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs207
open aux_sym_5167 MvPolynomial aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_9190.AuxNs896 aux_sym_9190.AuxNs4048
open Fintype (card)

namespace AuxNs3376

theorem aeval_eq_of_mvpoly_lem_60 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_416 c x P = aeval (Sum.elim c x) P := by
  rw [aux_sym_416, coe_eval₂Hom, aeval_def, algebraMap_int_eq]

theorem aux_sym_2151 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (AuxNs3157.AuxNs47.subst c q) = aeval (Sum.elim c x) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [AuxNs3157.AuxNs47.subst]
  | add q q' hq hq' => simp only [AuxNs3157.AuxNs47.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [AuxNs3157.AuxNs47.subst, map_mul, aeval_X] at hq ⊢
    rw [hq]
    rcases n with j | i <;> simp

theorem mvpoly_lem_10 {γ ι : Type} (c : γ → ℚ) (l : ι) (q : MvPolynomial (γ ⊕ ι) ℤ) :
    pderiv l (AuxNs3157.AuxNs47.subst c q) = AuxNs3157.AuxNs47.subst c (pderiv (Sum.inr l)
        q) := by
  classical
  induction q using MvPolynomial.induction_on with
  | C a => simp [AuxNs3157.AuxNs47.subst]
  | add q q' hq hq' => simp only [AuxNs3157.AuxNs47.subst, map_add] at hq hq' ⊢; rw [hq, hq']
  | mul_X q n hq =>
    simp only [AuxNs3157.AuxNs47.subst] at hq ⊢
    rcases n with j | i
    · simp [hq]
    · by_cases h : i = l <;> simp [hq, h]

theorem mvpoly_aeval_eq_lem_48 {γ ι : Type} (c : γ → ℚ) (x : ι → ℚ) (l : ι)
    (q : MvPolynomial (γ ⊕ ι) ℤ) :
    aeval x (pderiv l (AuxNs3157.AuxNs47.subst c q)) = aeval (Sum.elim c x) (pderiv (Sum.inr l)
        q) := by
  rw [mvpoly_lem_10, aux_sym_2151]

theorem aux_sym_3880 (hB : AuxNs3435) {g g' : ℕ} (h : g ≤ g') {τ : Type} {w : τ → ℚ} {y : ℚ}
    (hy : AuxNs6360 g w y) : AuxNs6360 g' w y := by
  obtain ⟨a, b, ha, hb, h0, hab⟩ := hy
  exact ⟨a, b, (hB τ τ g g' a a).1 h ha, (hB τ τ g g' b b).1 h hb, h0, hab⟩

theorem mvpoly_lem_83 (hB : AuxNs3435) {τ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial τ ℤ) :=
  (hB τ τ g g 0 0).2.1

theorem mvpoly_lem_307 (hB : AuxNs3435) {τ : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : aux_sym_388 g P) (i : τ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (hB τ τ g g P P).2.2.2.2.2.2.2.2.1 h i

theorem aux_sym_10023 (hB : AuxNs3435) {τ τ' : Type} {g : ℕ} {P : MvPolynomial τ ℤ}
    (h : aux_sym_388 g P)
    (f : τ → τ') : aux_sym_388 g (rename f P) :=
  (hB τ τ' g g P P).2.2.2.2.2.2.2.2.2.1 h f

theorem mvpoly_lem_256 (hB : AuxNs3435) {τ : Type} (g : ℕ) (p : Prop) [Decidable p] :
    aux_sym_388 g (if p then 1 else 0 : MvPolynomial τ ℤ) := by
  split_ifs
  · simpa using (hB τ τ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  · exact mvpoly_lem_83 hB g

variable {σ : Type} [Fintype σ] [DecidableEq σ] {r : ℕ} (𝓛 : AuxNs455 σ r)

def mvpolyMatrixDef_8 : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim (fun j => if l = .inl j then 1 else 0)
      (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyDef_209 (i : σ) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if i = j then 1 else 0) 0

def mvpolyMatrixFinsetDef : Matrix (σ ⊕ Fin r) (σ ⊕ Fin r) (MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ) :=
  Matrix.of fun a l => Sum.elim
    (fun j => if j ∈ Finset.univ.map 𝓛.e then (if l = .inl j then 1 else 0) else
      Sum.elim (fun l' => rename (Sum.map id Sum.inl) (pderiv (.inr l') (𝓛.R j))) 0 l)
    (fun i => pderiv (.inr l) (𝓛.ρ i)) a

def mvpolyDef_333 (k : Fin 𝓛.s) : σ ⊕ Fin r → MvPolynomial (𝓛.γ ⊕ (σ ⊕ Fin r)) ℤ :=
  Sum.elim (fun j => if j = 𝓛.e k then 1 else 0) 0

theorem eq_zero_of_mvpoly_sum_lem {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ}
    {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}
    (h_step_31185 : 𝓛.aux_sym_6738 x V A) (u : σ ⊕ Fin r → ℚ) (hσ : ∀ j, u (.inl j) = 0)
    (htan : ∀ i, ∑ l, aeval (Sum.elim 𝓛.c x) (pderiv (.inr l) (𝓛.ρ i)) * u l = 0) : u = 0 := by
  set J : Matrix (Fin r) (Fin r) ℚ :=
    Matrix.of fun i m => aeval (Sum.elim 𝓛.c x) (pderiv (.inr (.inr m)) (𝓛.ρ i)) with aux_sym_5952
  have aux_sym_6395 : J.det ≠ 0 := by
    have h := h_step_31185.aeval_fld_4
    rw [aux_sym_343, ← AlgHom.coe_toRingHom, RingHom.map_det] at h
    convert h using 2
    ext i m
    simp only [aux_sym_5952, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, AlgHom.coe_toRingHom]
    rw [mvpoly_aeval_eq_lem_48]
  have aux_sym_6589 : J.mulVec (u ∘ Sum.inr) = 0 := by
    funext i
    have h := htan i
    rw [Fintype.sum_sum_type] at h
    simpa [hσ, aux_sym_5952, Matrix.mulVec, dotProduct] using h
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 aux_sym_6589
  funext l
  rcases l with j | m
  · exact hσ j
  · exact congrFun h0 m

variable {𝓛} {x : σ ⊕ Fin r → ℚ} {V : Matrix σ (σ ⊕ Fin r) ℚ} {A : Matrix (Fin 𝓛.s) (σ ⊕ Fin r) ℚ}

omit [Fintype σ] in
theorem aux_lem_9706 (hB : AuxNs3435) {g : ℕ} (hS : 𝓛.AuxNs32 g) (a l : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyMatrixDef_8 𝓛 a l) := by
  rcases a with j | i
  · simp only [mvpolyMatrixDef_8, Matrix.of_apply, Sum.elim_inl]
    exact mvpoly_lem_256 hB _ _
  · exact mvpoly_lem_307 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem aux_lem_20573 (hB : AuxNs3435) (g : ℕ) (i : σ) (a : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyDef_209 𝓛 i a) := by
  rcases a with j | i'
  · exact mvpoly_lem_256 hB _ _
  · exact mvpoly_lem_83 hB _

omit [Fintype σ] in
theorem aux_lem_2672 (hB : AuxNs3435) {g : ℕ} (hS : 𝓛.AuxNs32 g) (a l : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyMatrixFinsetDef 𝓛 a l) := by
  rcases a with j | i
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      exact mvpoly_lem_256 hB _ _
    · simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      rcases l with l' | m
      · exact aux_sym_10023 hB (mvpoly_lem_307 hB (hS.2.1 j) (.inr l')) _
      · exact mvpoly_lem_83 hB _
  · exact mvpoly_lem_307 hB (hS.2.2 i) (.inr l)

omit [Fintype σ] in
theorem aux_lem_31027 (hB : AuxNs3435) (g : ℕ) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    aux_sym_388 (2 * g) (mvpolyDef_333 𝓛 k a) := by
  rcases a with j | i'
  · exact mvpoly_lem_256 hB _ _
  · exact mvpoly_lem_83 hB _

theorem aeval_sum_lem_12 (h_step_31185 : 𝓛.aux_sym_6738 x V A) (i : σ) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyMatrixDef_8 𝓛 a l) * V i l =
        aeval (Sum.elim 𝓛.c x) (mvpolyDef_209 𝓛 i a) := by
  rcases a with j | i'
  · simp [mvpolyMatrixDef_8, mvpolyDef_209, apply_ite, h_step_31185.dual i j]
  · simpa [mvpolyMatrixDef_8, mvpolyDef_209, aeval_eq_of_mvpoly_lem_60] using h_step_31185.tangent i i'

theorem eq_zero_of_aeval_sum_lem_2 (h_step_31185 : 𝓛.aux_sym_6738 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyMatrixDef_8 𝓛 a l) * u l = 0) : u = 0 := by
  refine eq_zero_of_mvpoly_sum_lem 𝓛 h_step_31185 u (fun j => ?_) (fun i => ?_)
  · simpa [mvpolyMatrixDef_8, apply_ite] using hu (.inl j)
  · simpa only [mvpolyMatrixDef_8, Matrix.of_apply, Sum.elim_inr] using hu (.inr i)

theorem aeval_sum_lem_5 (h_step_31185 : 𝓛.aux_sym_6738 x V A) (k : Fin 𝓛.s) (a : σ ⊕ Fin r) :
    ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyMatrixFinsetDef 𝓛 a l) * A k l =
        aeval (Sum.elim 𝓛.c x) (mvpolyDef_333 𝓛 k a) := by
  rcases a with j | i'
  · by_cases hj : j ∈ Finset.univ.map 𝓛.e
    · obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hj
      simp [mvpolyMatrixFinsetDef, mvpolyDef_333, apply_ite, h_step_31185.aux_sym_1516 k i, 𝓛.e.injective.eq_iff, eq_comm]
    · have aux_sym_8036 : j ≠ 𝓛.e k := fun h => hj (h ▸ Finset.mem_map_of_mem _ (Finset.mem_univ k))
      have h := (h_step_31185.aux_sym_8078 k).2 j hj
      simp only [aeval_eq_of_mvpoly_lem_60] at h
      simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hj, ↓reduceIte]
      simp [mvpolyDef_333, aux_sym_8036, Fintype.sum_sum_type, aeval_rename, Sum.elim_comp_map, h]
  · simpa [mvpolyMatrixFinsetDef, mvpolyDef_333, aeval_eq_of_mvpoly_lem_60] using (h_step_31185.aux_sym_8078 k).1 i'

theorem eq_zero_of_aeval_sum_lem_3 (h_step_31185 : 𝓛.aux_sym_6738 x V A) (u : σ ⊕ Fin r → ℚ)
    (hu : ∀ a, ∑ l, aeval (Sum.elim 𝓛.c x) (mvpolyMatrixFinsetDef 𝓛 a l) * u l = 0) : u = 0 := by
  have hσ : u ∘ Sum.inl = 0 := by
    refine h_step_31185.etale.2 _ (fun l hl => ?_) (fun i hi => ?_)
    · have h := hu (.inl l)
      simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hl, ↓reduceIte] at h
      simpa [apply_ite] using h
    · have h := hu (.inl i)
      simp only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inl, hi, ↓reduceIte, Fintype.sum_sum_type,
        Sum.elim_inr, Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, add_zero,
        aeval_rename, Sum.elim_comp_map] at h
      simp only [mvpoly_aeval_eq_lem_48, Function.comp_apply]
      rw [← h]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_comm]
      rfl
  exact eq_zero_of_mvpoly_sum_lem 𝓛 h_step_31185 u (fun j => congrFun hσ j)
    (fun i => by simpa only [mvpolyMatrixFinsetDef, Matrix.of_apply, Sum.elim_inr] using hu (.inr i))

end AuxNs3376

open AuxNs3376 in
theorem aux_lem_26352 : AuxNs3376 := by
  intro hB hC σ _ _ r g 𝓛 x V A hS h_step_31185 l
  have hsize : (card (σ ⊕ Fin r) + 1) * (2 * g + card (σ ⊕ Fin r) + 1) ≤
      auxDef_621 (card σ + r) g := by
    rw [Fintype.card_sum, Fintype.card_fin, auxDef_621]
    exact Nat.mul_le_mul le_rfl (by omega)
  refine ⟨fun i => ?_, fun k => ?_⟩
  · exact aux_sym_3880 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (mvpolyMatrixDef_8 𝓛)
      (mvpolyDef_209 𝓛 i) (V i) (aux_lem_9706 hB hS) (aux_lem_20573 hB g i) (eq_zero_of_aeval_sum_lem_2 h_step_31185)
          (aeval_sum_lem_12 h_step_31185 i) l)
  · exact aux_sym_3880 hB hsize (hC hB (2 * g) (σ ⊕ Fin r) _ ℚ (Sum.elim 𝓛.c x) (mvpolyMatrixFinsetDef 𝓛)
      (mvpolyDef_333 𝓛 k) (A k) (aux_lem_2672 hB hS) (aux_lem_31027 hB g k) (eq_zero_of_aeval_sum_lem_3 h_step_31185)
          (aeval_sum_lem_5 h_step_31185 k) l)

end aux_sym_4781.aux_sym_9190.AuxNs207
