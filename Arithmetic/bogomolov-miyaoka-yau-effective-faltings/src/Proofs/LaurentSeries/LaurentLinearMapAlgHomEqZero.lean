import Proofs.IntermediateField.IntermediateFieldDerivationTrace
import Proofs.LaurentSeries.LaurentAlgHomFinsetNeZero
import Proofs.Derivation.DerivationLaurentLinearMapEqZero
import Proofs.LaurentSeries.LaurentMatrixTraceMem
import Proofs.LaurentSeries.LaurentLinearMapRingHom
import Proofs.Derivation.DerivationLaurentAlgHomMem

namespace aux_sym_5167.AuxNs6291

open scoped Classical





open AuxNs834.LaurentAlgHomNs4 AuxNs834.LaurentMatrixNs AuxNs834.LaurentLinearMapNs
  AuxNs834.DerivationLaurentNs2 AuxNs834.DerivationLaurentNs3

variable {k F : Type} [Field k] [Field F] [Algebra k F] (P : aux_sym_9762 k F)

private theorem coeff_eq_zero_of_laurent_alg_hom_lem_7 (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    {n : ℕ} {h : F} (hh : z ^ n * h ∈ P.R) (j : ℕ) {l : ℤ} (hl : l < -(n : ℤ) + j) :
    (φ (h * z ^ j)).coeff l = 0 := by
  rw [mul_comm, coeff_eq_of_laurent_alg_hom_lem_2 φ hz]
  have := (hR _).1 hh (l - j + n) (by omega)
  rwa [coeff_eq_of_laurent_alg_hom_lem_2 φ hz, show l - j + n - n = l - j by ring] at this

private theorem linear_map_finset_mem_of_laurent_lem (φ : F →ₐ[k] LaurentSeries k) {z : F}
    (hz : φ z = HahnSeries.single 1 1) (hR : ∀ x : F, x ∈ P.R ↔ ∀ i < 0, (φ x).coeff i = 0)
    (h_step_27280 : z ∈ P.R) (π : F →ₗ[k] F) (h_step_54064 : ∀ v, π v ∈ P.R) (hπ : ∀ v ∈ P.R, π v = v)
    (n : ℕ) {f g : F} (hf : z ^ n * f ∈ P.R) (hg : z ^ n * g ∈ P.R) :
    ∑ i ∈ Finset.range (2 * n), (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
    ∑ i ∈ Finset.range (2 * n), (φ ((auxDef_48 φ z n ∘ₗ LinearMap.mulLeft k f ∘ₗ
      auxDef_48 φ z n ∘ₗ LinearMap.mulLeft k g - auxDef_48 φ z n ∘ₗ LinearMap.mulLeft k g ∘ₗ
      auxDef_48 φ z n ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i := by
  set T := auxDef_48 φ z n
  have h_step_45960 : ∀ m : ℕ, z ^ m ∈ P.R := fun m => pow_mem h_step_27280 m
  have hB : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ, (T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => mem_of_laurent_alg_hom_lem_2 P φ hz hR n fun i hi =>
      coeff_eq_zero_of_laurent_alg_hom_lem_7 P φ hz hR hh j (by omega)
  have hE : ∀ h, z ^ n * h ∈ P.R → ∀ j : ℕ,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ j) ∈ P.R :=
    fun h hh j => sub_mem (h_step_54064 _) (hB h hh j)
  have h_step_4308 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R,
      (π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ n * r) = 0 := by
    intro h hh r hr
    have hx : h * (z ^ n * r) ∈ P.R := by
      rw [← mul_assoc, mul_comm h]
      exact mul_mem hh hr
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hx, eq_of_laurent_alg_hom_lem_15 P φ z hR n hx, sub_self]
  have aux_sym_2947 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((π ∘ₗ LinearMap.mulLeft k h - T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i
        = 0 := by
    intro h hh r hr i _
    rw [show z ^ (2 * n) * r = z ^ n * (z ^ n * r) by ring, h_step_4308 h hh _ (mul_mem (h_step_45960 n) hr),
      map_zero, HahnSeries.coeff_zero]
  have aux_sym_4104 : ∀ h, z ^ n * h ∈ P.R → ∀ r ∈ P.R, ∀ i : ℕ, i < n →
      (φ ((T ∘ₗ LinearMap.mulLeft k h) (z ^ (2 * n) * r))).coeff i = 0 := by
    intro h hh r hr i hi
    have hx : h * (z ^ (2 * n) * r) = z ^ n * ((z ^ n * h) * r) := by ring
    have hy : (z ^ n * h) * r ∈ P.R := mul_mem hh hr
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hx, eq_of_laurent_alg_hom_lem_15 P φ z hR n (mul_mem (h_step_45960 n) hy), coeff_eq_of_laurent_alg_hom_lem_2 φ hz]
    exact (hR _).1 hy _ (by omega)
  have h1 := finset_coeff_mem_of_laurent_lem_2 P φ hz hR (T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hB f hf) (hE g hg) (h_step_4308 g hg) (aux_sym_4104 f hf)
  have h2 := finset_coeff_mem_of_laurent_lem_2 P φ hz hR (T ∘ₗ LinearMap.mulLeft k g)
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) n (2 * n) (by omega)
    (hB g hg) (hE f hf) (h_step_4308 f hf) (aux_sym_4104 g hg)
  have h3 := finset_coeff_mem_of_laurent_lem_2 P φ hz hR
    (π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
    (π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) n (2 * n) (by omega)
    (hE f hf) (hE g hg) (h_step_4308 g hg) (aux_sym_2947 f hf)
  have aux_sym_2202 : ∀ i : ℕ,
      (φ ((π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
        π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i =
      (φ ((T ∘ₗ LinearMap.mulLeft k f ∘ₗ T ∘ₗ LinearMap.mulLeft k g -
        T ∘ₗ LinearMap.mulLeft k g ∘ₗ T ∘ₗ LinearMap.mulLeft k f) (z ^ i))).coeff i +
      ((φ ((T ∘ₗ LinearMap.mulLeft k f) ((π ∘ₗ LinearMap.mulLeft k g -
          T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) -
      ((φ ((T ∘ₗ LinearMap.mulLeft k g) ((π ∘ₗ LinearMap.mulLeft k f -
          T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i) +
      ((φ ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f)
          ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g) (z ^ i)))).coeff i -
        (φ ((π ∘ₗ LinearMap.mulLeft k g - T ∘ₗ LinearMap.mulLeft k g)
          ((π ∘ₗ LinearMap.mulLeft k f - T ∘ₗ LinearMap.mulLeft k f) (z ^ i)))).coeff i) := by
    intro i
    simp only [← HahnSeries.coeff_sub, ← HahnSeries.coeff_add, ← map_sub, ← map_add]
    congr 2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
    abel
  rw [Finset.sum_congr rfl fun i _ => aux_sym_2202 i]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [h1, h2, h3]
  abel

theorem aux_lem_4916 : auxDef_5573 := by
  intro hT hH hO hU hD h_step_17529 hM hA hC h_step_7053 hV hP k F _ _ _ _ Φ P f g π h_step_54064 hπ
  have aux_sym_10234 : P.aux_sym_61 P.aux_sym_350 = 1 := P.aux_eq_lem_12895 hP
  obtain ⟨φ, hφ, h_step_47166⟩ := hH k F P P.aux_sym_350 aux_sym_10234
  have hR := aux_iff_lem_47 P hO h_step_7053 aux_sym_10234 φ hφ
  obtain ⟨δ, h_step_1962, h_step_50717, hδ⟩ := aux_lem_21649 P hD aux_sym_10234 φ hφ Φ
  have h_step_27280 : P.aux_sym_350 ∈ P.R := (h_step_7053 k F P _).2 (Or.inr (by rw [aux_sym_10234]; norm_num))
  have aux_sym_5406 : ∀ (x : F) (m : ℕ), (-(P.aux_sym_61 x)).toNat ≤ m → P.aux_sym_350 ^ m * x ∈ P.R := by
    intro x m hm
    rw [h_step_7053 k F P]
    have h1 : P.aux_decl_218 (m : ℤ) (P.aux_sym_350 ^ m) :=
      Or.inr (by rw [P.aux_lem_108 hM (P.aux_ne_zero_lem_266 hP), aux_sym_10234]; simp)
    exact P.aux_lem_27824 (by omega) (P.aux_sym_1014 hM h1 (Or.inr le_rfl : P.aux_decl_218 (P.aux_sym_61 x) x))
  set n := (-(P.aux_sym_61 f)).toNat ⊔ (-(P.aux_sym_61 g)).toNat
  have hf : P.aux_sym_350 ^ n * f ∈ P.R := aux_sym_5406 f n le_sup_left
  have hg : P.aux_sym_350 ^ n * g ∈ P.R := aux_sym_5406 g n le_sup_right
  have aux_sym_5181 : ∀ r ∈ P.R, (π ∘ₗ LinearMap.mulLeft k f ∘ₗ π ∘ₗ LinearMap.mulLeft k g -
      π ∘ₗ LinearMap.mulLeft k g ∘ₗ π ∘ₗ LinearMap.mulLeft k f) (P.aux_sym_350 ^ (2 * n) * r) = 0 := by
    intro r hr
    have hgr : g * (P.aux_sym_350 ^ (2 * n) * r) ∈ P.R := by
      rw [show g * (P.aux_sym_350 ^ (2 * n) * r) = (P.aux_sym_350 ^ n * g) * (P.aux_sym_350 ^ n * r) by ring]
      exact mul_mem hg (mul_mem (pow_mem h_step_27280 n) hr)
    have hfr : f * (P.aux_sym_350 ^ (2 * n) * r) ∈ P.R := by
      rw [show f * (P.aux_sym_350 ^ (2 * n) * r) = (P.aux_sym_350 ^ n * f) * (P.aux_sym_350 ^ n * r) by ring]
      exact mul_mem hf (mul_mem (pow_mem h_step_27280 n) hr)
    have h_step_35210 : f * (g * (P.aux_sym_350 ^ (2 * n) * r)) ∈ P.R := by
      rw [show f * (g * (P.aux_sym_350 ^ (2 * n) * r)) =
        (P.aux_sym_350 ^ n * f) * (P.aux_sym_350 ^ n * g) * r by ring]
      exact mul_mem (mul_mem hf hg) hr
    have h_step_4285 : g * (f * (P.aux_sym_350 ^ (2 * n) * r)) ∈ P.R := by
      rw [show g * (f * (P.aux_sym_350 ^ (2 * n) * r)) = f * (g * (P.aux_sym_350 ^ (2 * n) * r)) by ring]
      exact h_step_35210
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hπ _ hgr, hπ _ h_step_35210, hπ _ hfr, hπ _ h_step_4285, mul_left_comm, sub_self]
  obtain ⟨hfin, aux_sym_6778⟩ := finset_coeff_eq_of_laurent_lem P hT φ h_step_47166 hR _ (2 * n)
    (fun v => sub_mem (h_step_54064 _) (h_step_54064 _)) aux_sym_5181
  refine ⟨hfin, ?_⟩
  have hres : Φ.aux_sym_81 P (f * Φ.D g) = (φ (f * δ g)).coeff (-1) := by
    unfold Frame.aux_sym_81
    rw [coeff_eq_of_laurent_alg_hom_lem_4 P φ hφ, mul_div_assoc, hδ]
  unfold linearMapDef_20
  rw [aux_sym_6778, hres, finset_coeff_mem_of_derivation_lem P φ h_step_47166 hR δ h_step_1962 h_step_50717 n hf hg,
    ← linear_map_finset_mem_of_laurent_lem_2 P φ h_step_47166 hR n hf hg]
  exact linear_map_finset_mem_of_laurent_lem P φ h_step_47166 hR h_step_27280 π h_step_54064 hπ n hf hg

end aux_sym_5167.AuxNs6291
