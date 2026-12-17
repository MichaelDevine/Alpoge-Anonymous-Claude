module
public import Proofs.NumberField.NumberFieldPlaceMvpoly32

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6103
open aux_sym_4157 NumberField Height Real Module

def algHomSubalgebraDef_10 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) : AuxStruct13 K F where
  A := A.toSubring
  φ :=
    { toFun := fun y => φ ⟨y.1, y.2⟩
      map_one' := by first | exact map_one φ | (convert map_one φ using 2)
      map_mul' := fun y y' => by first | exact map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_mul φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2)
      map_zero' := by first | exact map_zero φ | (convert map_zero φ using 2)
      map_add' := fun y y' => by first | exact map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ | (convert map_add φ ⟨y.1, y.2⟩ ⟨y'.1, y'.2⟩ using 2) }

theorem eq_of_alg_hom_subalgebra_lem_2 {K F : Type} [Field K] [CharZero K] [Field F] [CharZero F] {A : Subalgebra ℚ K}
    (φ : A →ₐ[ℚ] F) {y : K} (hy : y ∈ A) : (algHomSubalgebraDef_10 φ).val y = φ ⟨y, hy⟩ := by
  unfold AuxStruct13.val
  split_ifs with h
  · rfl
  · exact absurd hy h

theorem aux_lem_10627 : auxDef_7078 := by
  intro hcover hbounds h_step_26222 h_step_40890 𝒟 err frame P m k N f hf aux_sym_706 ε hε
  classical
  obtain ⟨aux_sym_5928⟩ := hcover P m k N f hf
  obtain ⟨n, R, u, G, hR, hu, aux_sym_5952, hb⟩ := hbounds P m k N f aux_sym_706 aux_sym_5928
  have hε' : 0 < ε / (m + 1) := by positivity
  obtain ⟨G', hG'⟩ := frame P (Fin n) u hu aux_sym_5952 (ε / (m + 1)) hε'
  let t : Finset P.K := Finset.univ.image P.x ∪ Finset.univ.image f ∪ G ∪ G'
  let U : P.AuxNs5284 f :=
    { A := Algebra.adjoin ℚ (t : Set P.K)
      fg := ⟨t, rfl⟩
      aux_sym_6316 := fun i => Algebra.subset_adjoin (by simp [t])
      aux_sym_4011 := fun i => Algebra.subset_adjoin (by simp [t]) }
  refine ⟨U, fun d hd => ?_⟩
  obtain ⟨C, hC⟩ := hG' d hd
  refine ⟨C, (m + 2) * Real.log R, ?_⟩
  intro F _ _ hF φ
  let z : AuxStruct13 P.K F := algHomSubalgebraDef_10 φ
  have aux_sym_1515 : ∀ (y : P.K) (hy : y ∈ U.A), z.val y = φ ⟨y, hy⟩ := fun y hy => eq_of_alg_hom_subalgebra_lem_2 φ hy
  have h_step_19002 : ∀ y ∈ t, y ∈ z.A := fun y hy =>
    (Algebra.subset_adjoin (Finset.mem_coe.2 hy) : y ∈ Algebra.adjoin ℚ (t : Set P.K))
  have hG : ∀ g ∈ G, g ∈ z.A := fun g hg => h_step_19002 g (by simp [t, hg])
  have h_step_4584 : ∀ g ∈ G', g ∈ z.A := fun g hg => h_step_19002 g (by simp [t, hg])
  have hQ : ∀ q : ℚ, (q : P.K) ∈ z.A := fun q => by
    first
      | exact (U.A.algebraMap_mem q : _)
      | simpa using U.A.algebraMap_mem q
      | exact (by simpa [h_step_30292] using U.A.algebraMap_mem q : (q : P.K) ∈ U.A)
  obtain ⟨hy0, h_step_15536, h_step_43379, hg, aux_sym_7233, h_step_19602, hloc⟩ := hb F z hG
  have hfin := (h_step_40890 P F (fun b => z.val (P.x b))).2.2 hg
  have aux_sym_6778 := (h_step_40890 P F (fun b => z.val (P.x b))).1
  have hx0 : (fun b => z.val (P.x b)) ≠ 0 := by
    intro h
    have h0 : z.val (P.x 0) = 0 := congrFun h 0
    have h1 : (⟨P.x 0, U.aux_sym_6316 0⟩ : U.A) = 1 := Subtype.ext P.x_zero
    rw [aux_sym_1515 _ (U.aux_sym_6316 0), h1, map_one] at h0
    exact one_ne_zero h0
  have hsum := h_step_26222 F (Fin n) (Fin P.n) (Fin N) (Fin (P.M + 1)) m k R (fun i => z.val (f i))
    (fun b => z.val (P.x b)) (fun a => z.val (P.aux_sym_10671 (u a))) (fun a i => z.val (u a i))
    (numberFieldPlaceAevalDef_2 P fun b => z.val (P.x b)) aux_sym_7233 h_step_19602 hR hy0 hx0 h_step_15536 h_step_43379 hfin hloc
  have hframe : ∀ l : Fin m, aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i))
      (aux_sym_7233 l) (h_step_19602 l) ≤ ε / (m + 1) * logHeight (fun i => z.val (P.x i)) + err C (Real.log |(discr F : ℝ)|) :=
    fun l => hC F hF z h_step_4584 hQ (aux_sym_7233 l) (h_step_19602 l)
  have hS : ∑ l : Fin m, aux_sym_5267 (fun β => z.val (P.aux_sym_10671 (u β))) (fun β i => z.val (u β i))
      (aux_sym_7233 l) (h_step_19602 l) ≤ m * (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
        err C (Real.log |(discr F : ℝ)|)) := by
    calc _ ≤ ∑ _l : Fin m, (ε / (m + 1) * logHeight (fun i => z.val (P.x i)) +
          err C (Real.log |(discr F : ℝ)|)) := Finset.sum_le_sum fun l _ => hframe l
      _ = _ := by
        first
          | rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          | simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, smul_eq_mul]
          | (simp; ring)
  have hH : 0 ≤ logHeight (fun i => z.val (P.x i)) := by
    first
      | exact logHeight_nonneg _
      | exact Real.log_nonneg (one_le_mulHeight _)
      | (unfold logHeight; positivity)
  have hm : (m : ℝ) * (ε / (m + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  have h_step_39551 : (m : ℝ) * (ε / (m + 1)) * logHeight (fun i => z.val (P.x i)) ≤
      ε * logHeight (fun i => z.val (P.x i)) := mul_le_mul_of_nonneg_right hm hH
  have hD : (0 : ℝ) < d := by
    rw [← hF]
    first
      | exact_mod_cast Module.finrank_pos
      | exact_mod_cast FiniteDimensional.finrank_pos
  have aux_sym_6653 : (d : ℝ) ≠ 0 := hD.ne'
  rw [hF] at aux_sym_6778 hsum
  have aux_sym_5223 : logHeight (fun i => φ ⟨f i, U.aux_sym_4011 i⟩) = logHeight (fun i => z.val (f i)) := by
    congr 1; funext i; exact (aux_sym_1515 _ _).symm
  have ex : logHeight (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) = logHeight (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (aux_sym_1515 _ _).symm
  have aux_sym_4369 : P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) = P.logSumDef_13 (fun i => z.val (P.x i)) := by
    congr 1; funext i; exact (aux_sym_1515 _ _).symm
  show logHeight (fun i => φ ⟨f i, U.aux_sym_4011 i⟩) / d ≤ m * P.logSumDef_13 (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) +
    (k + ε) * (logHeight (fun i => φ ⟨P.x i, U.aux_sym_6316 i⟩) / d) +
      (m * (err C (Real.log |(discr F : ℝ)|) / d) + (m + 2) * Real.log R)
  rw [aux_sym_5223, ex, aux_sym_4369, aux_sym_6778, div_le_iff₀ hD]
  calc _ ≤ (m : ℝ) * (∑ᶠ (w) (_ : numberFieldPlaceAevalDef_2 P (fun b => z.val (P.x b)) w), aux_sym_4393 w) +
        (k + ε) * logHeight (fun i => z.val (P.x i)) + m * err C (Real.log |(discr F : ℝ)|) +
        (m + 2) * Real.log R * d := by linear_combination hsum + hS + h_step_39551
    _ = _ := by
      first
        | (field_simp; ring)
        | field_simp
        | (rw [eq_comm]; field_simp; ring)

end aux_sym_5167.V.AuxNs6103
