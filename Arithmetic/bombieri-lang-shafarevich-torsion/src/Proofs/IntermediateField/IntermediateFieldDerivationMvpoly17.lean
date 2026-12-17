import Proofs.General.AuxLemmas610
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixNeZero2
import Proofs.Valuation.ValuationDerivationAlgHomMem

noncomputable section

open aux_sym_5167.V.aux_sym_956 aux_sym_5167.AuxNs5459.IntermediateFieldDerivationNs34 aux_sym_5167.AuxNs5459.AuxNs583

namespace aux_sym_5167.AuxNs5459.AuxNs376

namespace IntermediateFieldDerivationNs11

variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ}

theorem lin_indep_lem_67 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0) : LinearIndependent K D := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := congrArg (fun E : Derivation k K K => E (ξ i)) hg
  simpa [hD] using h

theorem det_eq_of_derivation_matrix_lem {P : ℕ} (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K)
    (D D' : Fin n → Derivation k K K) (T : Matrix (Fin n) (Fin n) K)
    (hT : ∀ j z, D' j z = ∑ m, T j m * D m z) (α : Fin (n + 1) → Fin P) :
    aux_sym_14 (derivationLinearMapDef_5 ω ε D') α = T.det * aux_sym_14 (derivationLinearMapDef_5 ω ε D) α := by
  have hD' : ∀ j, D' j = ∑ m, T j m • D m := fun j => by
    ext z
    simp [hT]
  have h_step_47478 : (Matrix.of fun a b => derivationLinearMapDef_5 ω ε D' a (α b)) =
      aux_decl_500 T * Matrix.of fun a b => derivationLinearMapDef_5 ω ε D a (α b) := by
    ext a b
    cases a using Fin.cases with
    | zero => simp [Matrix.mul_apply, Fin.sum_univ_succ, aux_decl_500, derivationLinearMapDef_5]
    | succ j => simp [Matrix.mul_apply, Fin.sum_univ_succ, aux_decl_500, derivationLinearMapDef_5, hD']
  rw [aux_sym_14, aux_sym_14, h_step_47478, Matrix.det_mul, det_eq_lem_55]

variable [CharZero k]

theorem derivation_exists_of_lin_indep_linear_map_lem (h_step_48183 : AuxNs2882) (Y : AuxNs400 k K) {P : ℕ}
    (ω : Fin P → Derivation k K K →ₗ[K] K) (ε : Fin P → K) (hK : HasTrdeg2 k K n)
    (aux_sym_2099 : ∀ D : Fin n → Derivation k K K, LinearIndependent K D →
      ∃ α, aux_sym_14 (derivationLinearMapDef_5 ω ε D) α ≠ 0) :
    ∃ (ξ : Fin n → K) (D : Fin n → Derivation k K K) (l : _) (ζ : K),
      derivationAlgHomDef_32 Y.x ω ε ξ D l ζ := by
  classical
  obtain ⟨h_step_55555, h_step_12211⟩ := hK
  obtain ⟨aux_sym_1531, hD0⟩ := derivation_eq_lem_12 h_step_12211
  obtain ⟨α0, hα0⟩ := aux_sym_2099 aux_sym_1531 (lin_indep_lem_67 hD0)
  let z : Fin (Y.M + 1) × (Fin (n + 1) → Fin P) → K := fun p =>
    Y.x p.1 * aux_sym_14 (derivationLinearMapDef_5 ω ε aux_sym_1531) p.2
  have h_step_18726 : z (0, α0) ≠ 0 := by simp [z, Y.x_zero, hα0]
  have hadj : IntermediateField.adjoin k (Set.range fun p => z p / z (0, α0)) = ⊤ := by
    rw [eq_top_iff, ← Y.intermediate_field_fld_3]
    apply IntermediateField.adjoin.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨(b, α0), by simp [z, Y.x_zero, hα0]⟩
  obtain ⟨ζ, h_step_26873, aux_sym_4691, hbasis, hdom⟩ := h_step_48183 k K _ n z (0, α0) ⟨h_step_55555, h_step_12211⟩ h_step_18726 hadj
  obtain ⟨D, hD⟩ := derivation_eq_lem_12 hbasis
  let T : Matrix (Fin n) (Fin n) K := Matrix.of fun j m => aux_sym_1531 j (ζ m.succ / ζ 0)
  have hT : ∀ j w, aux_sym_1531 j w = ∑ m, T j m * D m w := fun j w => sum_eq_of_derivation_lem_34 hbasis hD (aux_sym_1531 j) w
  have aux_sym_6395 : T.det ≠ 0 := by
    let S : Matrix (Fin n) (Fin n) K := Matrix.of fun m j => D m (h_step_55555 j)
    have hTS : T * S = 1 := by
      ext j j'
      have h := hD0 j' j
      rw [hT] at h
      simp only [T, Matrix.of_apply] at h
      rw [Matrix.mul_apply, Matrix.one_apply]
      simp only [T, S, Matrix.of_apply]
      rw [h]
      by_cases hj : j = j'
      · simp [hj]
      · simp [hj, Ne.symm hj]
    exact left_ne_zero_of_mul_eq_one (by rw [← Matrix.det_mul, hTS, Matrix.det_one])
  have h_step_19501 := det_eq_of_derivation_matrix_lem ω ε D aux_sym_1531 T hT
  choose c hc using fun i => (Submodule.mem_span_range_iff_exists_fun k).1 (h_step_26873 i)
  have aux_sym_1515 : ∀ i, (Fin.cons 1 (fun j => ζ j.succ / ζ 0) : Fin (n + 1) → K) i * (ζ 0 / T.det) =
      (T.det)⁻¹ * ζ i := by
    intro i
    cases i using Fin.cases with
    | zero => simp; ring
    | succ j => simp; field_simp
  refine ⟨fun j => ζ j.succ / ζ 0, D, fun i a α => c i (a, α), ζ 0 / T.det, hbasis, hD,
    div_ne_zero aux_sym_4691 aux_sym_6395, ?_, ?_⟩
  · intro i
    rw [aux_sym_1515, ← hc i]
    simp only [aux_sym_71, z, h_step_19501, Fintype.sum_prod_type, Algebra.smul_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
  · intro a α
    have h := (hdom (a, α)).aux_lem_454 (T.det)⁻¹
    simp only [z, h_step_19501] at h
    convert h using 1
    · funext i
      exact aux_sym_1515 i
    · field_simp

theorem prod_eq_of_derivation_lem_12 {ξ : Fin n → K} {D : Fin n → Derivation k K K}
    (hξ : IsTranscendenceBasis k ξ) (hD : ∀ i j, D j (ξ i) = if i = j then 1 else 0)
    (z : Fin n → K) :
    AuxNs5216.aux_sym_343 D z • wedgeD_2 k n ξ = (∏ i, z i)⁻¹ • wedgeD_2 k n z := by
  rw [matrix_det_eq_lem_21 hξ hD z, smul_smul]
  congr 1
  have h : (Matrix.of fun a i => D a (z i) / z i) =
      Matrix.of fun a i => (z i)⁻¹ * (Matrix.of fun a i => D a (z i)) a i := by
    ext a i
    simp [div_eq_inv_mul]
  rw [AuxNs5216.aux_sym_343, h, Matrix.det_mul_row, Finset.prod_inv_distrib]


theorem of_derivation_mvpoly_lem_9 {Y₀ Y : AuxNs400 k K} {s d r P : ℕ}
    {g : Fin s → MvPolynomial (Fin (Y₀.M + 1)) k} {ω : Fin P → Derivation k K K →ₗ[K] K}
    {ε : Fin P → K} (hK : HasTrdeg2 k K n) (hML : derivationMvpolyLinIndepDef Y₀ Y g d n r ω ε) {ξ : Fin n → K}
    {D : Fin n → Derivation k K K} {l : Fin (n + 1) → Fin (Y.M + 1) → (Fin (n + 1) → Fin P) → k}
    {ζ : K} (hN : derivationAlgHomDef_32 Y.x ω ε ξ D l ζ) {m j : ℕ} {w : K} (hjm : j < m) (hw : w ≠ 0)
    (hS : AuxNs6166 k Y.x ξ ((r + 1) * m) j w) : IsLogGeneralTypeInternal g d Y₀.x n := by
  obtain ⟨hξ, hD, hζ, h_step_16059, -⟩ := hN
  set T : PluriFormInternal k K n m := PiTensorProduct.tprod K fun _ : Fin m => wedgeD_2 k n ξ with hT
  set e : Fin (n + 1) → K := Fin.cons 1 ξ with he
  refine ⟨hK, m, fun i => (w * e i * ζ ^ m) • T, ⟨?_, ξ, hξ.1, fun i => ?_⟩, fun i O hO => ?_⟩
  · exact smul_ne_zero (mul_ne_zero (mul_ne_zero hw (by simp [he])) (pow_ne_zero _ hζ))
      (aux_ne_zero_lem_177 hξ m)
  · simp only [he, Fin.cons_succ, Fin.cons_zero, smul_smul]
    congr 1
    ring
  obtain ⟨b, hb⟩ := Finite.exists_max fun b => O.valuation (Y.x b)
  obtain ⟨i₀, hi₀⟩ := Finite.exists_max fun i => O.valuation (e i)
  have aux_sym_3753 : 1 ≤ O.valuation (e i₀) := by simpa [he] using hi₀ 0
  have aux_sym_8036 : e i₀ ≠ 0 := fun h => by simp [h] at aux_sym_3753
  have hxb := Y.x_ne b
  have hy : ∀ a, Y.x a / Y.x b ∈ O := aux_mem_lem_858 hxb hb
  obtain ⟨z, hz, hc⟩ := hML.2 O hO b hy
  choose c h_step_29086 h_step_36264 using hc
  set C : K := ∑ a, ∑ α, algebraMap k K (l i₀ a α) * (Y.x a / Y.x b) * c α with hC
  have aux_sym_8237 : C ∈ O :=
    sum_mem fun a _ => sum_mem fun α _ => mul_mem (mul_mem (hO _) (hy a)) (h_step_29086 α)
  have h_step_2030 : e i₀ * ζ = C * Y.x b ^ (r + 1) * AuxNs5216.aux_sym_343 D z := by
    rw [← h_step_16059 i₀]
    simp only [aux_sym_71, h_step_36264, hC, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => ?_
    field_simp
    ring
  have hW : (e i₀ * ζ) • wedgeD_2 k n ξ = (C * Y.x b ^ (r + 1) / ∏ i, z i) • wedgeD_2 k n z := by
    rw [h_step_2030, mul_smul, prod_eq_of_derivation_lem_12 hξ hD z, smul_smul, div_eq_mul_inv]
  have hd : w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m ∈ O := by
    obtain ⟨i', hi'⟩ := hS b O hO
    have hpos : 0 < O.valuation (e i₀ ^ m) := by
      rw [map_pow]
      exact pow_pos (lt_of_lt_of_le zero_lt_one aux_sym_3753) m
    rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos, map_mul]
    calc O.valuation (w * Y.x b ^ ((r + 1) * m)) * O.valuation (e i)
        ≤ O.valuation (e i₀) ^ j * O.valuation (e i₀) := by
          refine mul_le_mul' (hi'.trans ?_) (hi₀ i)
          rw [map_pow]
          exact pow_le_pow_left₀ zero_le (hi₀ i') j
      _ = O.valuation (e i₀) ^ (j + 1) := (pow_succ _ _).symm
      _ ≤ O.valuation (e i₀) ^ m := pow_le_pow_right₀ aux_sym_3753 hjm
      _ = O.valuation (e i₀ ^ m) := (map_pow _ _ _).symm
  have aux_sym_8200 : ∀ (a : K) (v : ⋀[K]^n (Ω[K⁄k])),
      (PiTensorProduct.tprod K fun _ : Fin m => a • v : PluriFormInternal k K n m) =
        a ^ m • PiTensorProduct.tprod K fun _ : Fin m => v := fun a v => by
    have h := (PiTensorProduct.tprod K).map_smul_univ (fun _ : Fin m => a) fun _ => v
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using h
  refine ⟨1, fun _ => w * Y.x b ^ ((r + 1) * m) * e i / e i₀ ^ m * C ^ m, fun _ _ => z,
    fun _ => mul_mem hd (pow_mem aux_sym_8237 m), fun _ _ i' => hz i', ?_⟩
  rw [Fin.sum_univ_one]
  beta_reduce
  have h1 : T = ((e i₀ * ζ) ^ m)⁻¹ • (PiTensorProduct.tprod K fun _ : Fin m =>
      (e i₀ * ζ) • wedgeD_2 k n ξ : PluriFormInternal k K n m) := by
    rw [aux_sym_8200, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ (mul_ne_zero aux_sym_8036 hζ)), one_smul]
  rw [h1, hW, aux_sym_8200, smul_smul, smul_smul, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  have h2 : e i₀ ^ m ≠ 0 := pow_ne_zero _ aux_sym_8036
  have h3 : ζ ^ m ≠ 0 := pow_ne_zero _ hζ
  rw [pow_mul, mul_pow, div_pow, mul_pow]
  field_simp

end IntermediateFieldDerivationNs11

open IntermediateFieldDerivationNs11

theorem aux_lem_13776 : auxDef_4362 := by
  intro h_step_48183 k K _ _ _ _ Y₀ Y n s d r P g ω ε hK hML
  obtain ⟨ξ, D, l, ζ, hN⟩ := derivation_exists_of_lin_indep_linear_map_lem h_step_48183 Y ω ε hK hML.1
  exact ⟨ξ, D, l, ζ, hN, fun m j w hjm hw hS => of_derivation_mvpoly_lem_9 hK hML hN hjm hw hS⟩

end aux_sym_5167.AuxNs5459.AuxNs376
