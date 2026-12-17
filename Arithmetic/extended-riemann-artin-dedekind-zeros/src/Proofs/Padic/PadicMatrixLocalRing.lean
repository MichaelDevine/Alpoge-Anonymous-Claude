module

public import Proofs.Measure.MeasurableMeasureIntegralEqZero5
public import Proofs.Matrix.MatrixLocalRingFinset
public import Proofs.Measure.MeasureFinsetCard2
public import Mathlib.NumberTheory.Padics.RingHoms

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs214

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020

def matrixSumDef_13 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R) (X : τ → R) :
    τ → R := by
  classical
  exact fun t => if h : ∃ x, e x = t then ∑ d, g h.choose.2 d * X (e (h.choose.1, d)) else X t

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W}

namespace AuxNs2303

theorem sum_eq_of_matrix_lem_28 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g : Matrix Δ Δ R) (X : τ → R) (k : κ) (d : Δ) :
    matrixSumDef_13 e g X (e (k, d)) = ∑ d', g d d' * X (e (k, d')) := by
  have h : ∃ x, e x = e (k, d) := ⟨(k, d), rfl⟩
  have hc : h.choose = (k, d) := he h.choose_spec
  simp only [matrixSumDef_13]
  rw [dif_pos h, hc]

theorem eq_of_matrix_lem_120 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] (e : κ × Δ → τ) (g : Matrix Δ Δ R)
    (X : τ → R) {t : τ} (ht : ¬∃ x, e x = t) : matrixSumDef_13 e g X t = X t := by
  simp only [matrixSumDef_13]
  rw [dif_neg ht]

theorem eq_of_matrix_lem_891 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] {e : κ × Δ → τ} (he : Function.Injective e)
    (g h : Matrix Δ Δ R) (X : τ → R) : matrixSumDef_13 e (g * h) X = matrixSumDef_13 e g (matrixSumDef_13 e h X) := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    simp only [sum_eq_of_matrix_lem_28 he, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm
  · rw [eq_of_matrix_lem_120 e _ _ ht, eq_of_matrix_lem_120 e _ _ ht, eq_of_matrix_lem_120 e _ _ ht]

theorem matrix_eq_lem_204 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (X : τ → R) : matrixSumDef_13 e (1 : Matrix Δ Δ R) X = X := by
  funext t
  by_cases ht : ∃ x, e x = t
  · obtain ⟨⟨k, d⟩, rfl⟩ := ht
    rw [sum_eq_of_matrix_lem_28 he]
    simp [Matrix.one_apply]
  · exact eq_of_matrix_lem_120 e _ _ ht

theorem matrix_eq_lem_293 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (α γ : Δ) (c : R) (X : τ → R) (k : κ) (d : Δ) :
    matrixSumDef_13 e (Matrix.transvection α γ c) X (e (k, d)) =
      if d = α then X (e (k, α)) + c * X (e (k, γ)) else X (e (k, d)) := by
  rw [sum_eq_of_matrix_lem_28 he]
  split_ifs with hd
  · rw [hd]
    have h := Matrix.transvection_mul_apply_same (i := α) (j := γ) () c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h
  · have h := Matrix.transvection_mul_apply_of_ne (i := α) (j := γ) d () hd c (Matrix.of fun d' (_ : Unit) => X (e (k, d')))
    simpa only [Matrix.mul_apply, Matrix.of_apply] using h

def matrixDef_330 {R κ Δ τ : Type} [CommRing R] [Fintype Δ] [DecidableEq Δ] {e : κ × Δ → τ}
    (he : Function.Injective e) (g h : Matrix Δ Δ R) (hgh : g * h = 1) (h_step_51965 : h * g = 1) :
    (τ → R) ≃ (τ → R) where
  toFun := matrixSumDef_13 e g
  invFun := matrixSumDef_13 e h
  left_inv X := by
    show matrixSumDef_13 e h (matrixSumDef_13 e g X) = X
    rw [← eq_of_matrix_lem_891 he, h_step_51965, matrix_eq_lem_204 he]
  right_inv X := by
    show matrixSumDef_13 e g (matrixSumDef_13 e h X) = X
    rw [← eq_of_matrix_lem_891 he, hgh, matrix_eq_lem_204 he]

def auxDef_363 {R τ : Type} [CommRing R] [DecidableEq τ] {a b : τ} (hab : a ≠ b) (c : R) :
    (τ → R) ≃ (τ → R) where
  toFun x := Function.update x a (x a + c * x b)
  invFun x := Function.update x a (x a - c * x b)
  left_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]
  right_inv x := by
    funext j
    rcases eq_or_ne j a with rfl | hj
    · simp [Function.update_of_ne hab.symm]
    · simp [Function.update_of_ne hj]

theorem of_matrix_zmod_lem_3 {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {g h : Matrix Δ Δ (ZMod (p ^ n))} (hgh : g * h = 1)
    (h_step_51965 : h * g = 1) {G : aux_sym_1797 → τ → ZMod (p ^ n)} (hG : AuxNs2909 G) : AuxNs2909 fun ω => matrixSumDef_13 e g (G ω) := by
  have h' : AuxNs2909 fun ω => matrixDef_330 he g h hgh h_step_51965 (G ω) := hG.comp (aux_lem_18682 _)
  exact h'

theorem matrix_zmod_of_nnreal_lem_4 (S : aux_sym_10109 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, aux_sym_9833.AuxNs5949 n (A t)) (d : Δ → (ZMod (p ^ n))ˣ) {F : aux_sym_1797 → τ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n A (fun ω => matrixSumDef_13 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) (F ω)) =
      aux_sym_9833.Cone.aux_decl_413 S n A F := by
  have hu : ∀ t, ∃ u : (ZMod (p ^ n))ˣ, ∀ X : τ → ZMod (p ^ n),
      matrixSumDef_13 e (Matrix.diagonal fun i => (d i : ZMod (p ^ n))) X t = u * X t := by
    intro t
    by_cases ht : ∃ x, e x = t
    · obtain ⟨⟨k, j⟩, rfl⟩ := ht
      refine ⟨d j, fun X => ?_⟩
      rw [sum_eq_of_matrix_lem_28 he]
      simp [Matrix.diagonal_apply]
    · exact ⟨1, fun X => by rw [eq_of_matrix_lem_120 e _ _ ht]; simp⟩
  choose u hu using hu
  simp only [aux_sym_9833.Cone.aux_decl_413, hu]
  exact aux_eq_lem_11186 fun t _ =>
    aux_sym_9833.Cone.eq_of_zmod_lem_334 S (hA t) (u t) (((aux_iff_lem_1763 (E := fun α ω => F ω α)).1 hF).1 t)

theorem matrix_eq_of_zmod_nnreal_lem_4 (S : aux_sym_10109 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ]
    [DecidableEq τ] {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0}
    (hA : ∀ t, aux_sym_9833.AuxNs5949 n (A t)) (h_step_10671 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) {α γ : Δ} (hαγ : α ≠ γ)
    (c : ZMod (p ^ n)) {F : aux_sym_1797 → τ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    AuxNs2909 (fun ω => matrixSumDef_13 e (Matrix.transvection α γ c) (F ω)) ∧
      aux_sym_9833.Cone.aux_decl_413 S n A (fun ω => matrixSumDef_13 e (Matrix.transvection α γ c) (F ω)) = aux_sym_9833.Cone.aux_decl_413 S n A F := by
  set T := Matrix.transvection α γ c with hT
  suffices key : ∀ s : Finset τ, AuxNs2909 (fun ω t => if t ∈ s then matrixSumDef_13 e T (F ω) t else F ω t) ∧
      aux_sym_9833.Cone.aux_decl_413 S n A (fun ω t => if t ∈ s then matrixSumDef_13 e T (F ω) t else F ω t) = aux_sym_9833.Cone.aux_decl_413 S n A F by
    simpa using key Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨by simpa using hF, by simp⟩
  | @insert t0 s aux_sym_9449 ih =>
    obtain ⟨hU, hM⟩ := ih
    set aux_sym_4529 : aux_sym_1797 → τ → ZMod (p ^ n) := fun ω t => if t ∈ s then matrixSumDef_13 e T (F ω) t else F ω t with h_step_44884
    by_cases hk : ∃ k, e (k, α) = t0
    · obtain ⟨k, rfl⟩ := hk
      have hα : ∀ ω, matrixSumDef_13 e T (F ω) (e (k, α)) = F ω (e (k, α)) + c * F ω (e (k, γ)) := fun ω => by
        rw [hT, matrix_eq_lem_293 he, if_pos rfl]
      have hγ : ∀ ω, matrixSumDef_13 e T (F ω) (e (k, γ)) = F ω (e (k, γ)) := fun ω => by
        rw [hT, matrix_eq_lem_293 he, if_neg hαγ.symm]
      have aux_sym_8036 : e (k, α) ≠ e (k, γ) := fun h => hαγ (congrArg Prod.snd (he h))
      have aux_sym_5944 : (fun ω t => if t ∈ insert (e (k, α)) s then matrixSumDef_13 e T (F ω) t else F ω t) =
          fun ω => Function.update (aux_sym_4529 ω) (e (k, α)) (aux_sym_4529 ω (e (k, α)) + c * aux_sym_4529 ω (e (k, γ))) := by
        funext ω t
        by_cases h_step_36891 : t = e (k, α)
        · subst h_step_36891
          simp [h_step_44884, aux_sym_9449, hα, hγ]
        · simp [h_step_44884, Function.update_of_ne h_step_36891, Finset.mem_insert, h_step_36891]
      have hst : ∀ m, ∀ μ ∈ aux_decl_165 p, A (e (k, α)) (m + ((0 : Fin 2) : ℕ)) μ ≤ A (e (k, γ)) m μ := by
        intro m μ _
        rw [h_step_10671 k α γ]
        simp
      have h_step_45126 := aux_sym_9833.Cone.zmod_lem_109 S hA aux_sym_8036 0 hst 1 c hU
      simp only [Fin.val_zero, pow_zero, one_mul, Units.val_one] at h_step_45126
      have hU' : AuxNs2909 fun ω => auxDef_363 aux_sym_8036 c (aux_sym_4529 ω) := hU.comp (aux_lem_18682 _)
      rw [aux_sym_5944]
      exact ⟨hU', h_step_45126.trans hM⟩
    · have aux_sym_5944 : (fun ω t => if t ∈ insert t0 s then matrixSumDef_13 e T (F ω) t else F ω t) = aux_sym_4529 := by
        funext ω t
        by_cases h_step_36891 : t = t0
        · subst h_step_36891
          have hfix : matrixSumDef_13 e T (F ω) t = F ω t := by
            by_cases hx : ∃ x, e x = t
            · obtain ⟨⟨k, d⟩, rfl⟩ := hx
              have hd : d ≠ α := fun hd => hk ⟨k, by rw [hd]⟩
              rw [hT, matrix_eq_lem_293 he, if_neg hd]
            · exact eq_of_matrix_lem_120 e _ _ hx
          simp [h_step_44884, aux_sym_9449, hfix]
        · simp [h_step_44884, Finset.mem_insert, h_step_36891]
      rw [aux_sym_5944]
      exact ⟨hU, hM⟩

end AuxNs2303

theorem matrix_zmod_eq_of_nnreal_lem (S : aux_sym_10109 D) {n : ℕ} {κ Δ τ : Type} [Fintype Δ] [DecidableEq Δ] [Fintype τ] [DecidableEq τ]
    {e : κ × Δ → τ} (he : Function.Injective e) {A : τ → ℕ → ℝ → ℝ≥0} (hA : ∀ t, aux_sym_9833.AuxNs5949 n (A t))
    (h_step_10671 : ∀ k d d', A (e (k, d)) = A (e (k, d'))) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : aux_sym_1797 → τ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n A (fun ω => matrixSumDef_13 e (g : Matrix Δ Δ (ZMod (p ^ n))) (F ω)) = aux_sym_9833.Cone.aux_decl_413 S n A F := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · haveI : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
    congr 1
    funext ω
    exact Subsingleton.elim _ _
  haveI : Fact (1 < p ^ n) := ⟨Nat.one_lt_pow hn.ne' (Fact.out : p.Prime).one_lt⟩
  haveI : IsLocalRing (ZMod (p ^ n)) :=
    IsLocalRing.of_surjective (PadicInt.toZModPow (p := p) n) (ZMod.ringHom_surjective _)
  have key := AuxNs2303.of_matrix_local_ring_lem (R := ZMod (p ^ n)) (Δ := Δ)
    (fun g => ∀ G : aux_sym_1797 → τ → ZMod (p ^ n), AuxNs2909 G →
      AuxNs2909 (fun ω => matrixSumDef_13 e g (G ω)) ∧ aux_sym_9833.Cone.aux_decl_413 S n A (fun ω => matrixSumDef_13 e g (G ω)) = aux_sym_9833.Cone.aux_decl_413 S n A G)
    (fun d G hG => ⟨AuxNs2303.of_matrix_zmod_lem_3 he (h := Matrix.diagonal fun i => ((d i)⁻¹ : (ZMod (p ^ n))ˣ))
        (by simp [Matrix.diagonal_mul_diagonal]) (by simp [Matrix.diagonal_mul_diagonal]) hG,
      AuxNs2303.matrix_zmod_of_nnreal_lem_4 S he hA d hG⟩)
    (fun g α γ c hαγ ih G hG => by
      obtain ⟨h1, h2⟩ := ih G hG
      obtain ⟨h3, h4⟩ := AuxNs2303.matrix_eq_of_zmod_nnreal_lem_4 S he hA h_step_10671 hαγ c h1
      simp only [AuxNs2303.eq_of_matrix_lem_891 he]
      exact ⟨h3, h4.trans h2⟩) g
  exact (key F hF).2

theorem matrix_zmod_of_nnreal_lem (S : aux_sym_10109 D) {n : ℕ} {κ Δ : Type} [Fintype κ] [DecidableEq κ] [Fintype Δ] [DecidableEq Δ]
    {b : κ → ℕ → ℝ → ℝ≥0} (hb : ∀ k, aux_sym_9833.AuxNs5949 n (b k)) (g : (Matrix Δ Δ (ZMod (p ^ n)))ˣ)
    {F : aux_sym_1797 → κ × Δ → ZMod (p ^ n)} (hF : AuxNs2909 F) :
    aux_sym_9833.Cone.aux_decl_413 S n (fun x : κ × Δ => b x.1) (fun ω (x : κ × Δ) => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * F ω (x.1, d)) =
      aux_sym_9833.Cone.aux_decl_413 S n (fun x : κ × Δ => b x.1) F := by
  have h := matrix_zmod_eq_of_nnreal_lem S (e := (id : κ × Δ → κ × Δ)) Function.injective_id (A := fun x : κ × Δ => b x.1)
    (fun x => hb x.1) (fun _ _ _ => rfl) g hF
  have hg : ∀ X : κ × Δ → ZMod (p ^ n), matrixSumDef_13 (id : κ × Δ → κ × Δ) (g : Matrix Δ Δ (ZMod (p ^ n))) X =
      fun x => ∑ d, (g : Matrix Δ Δ (ZMod (p ^ n))) x.2 d * X (x.1, d) := by
    intro X
    funext x
    simpa using AuxNs2303.sum_eq_of_matrix_lem_28 (e := (id : κ × Δ → κ × Δ)) Function.injective_id
      (g : Matrix Δ Δ (ZMod (p ^ n))) X x.1 x.2
  simpa only [hg] using h

end aux_sym_10207.AuxNs214
