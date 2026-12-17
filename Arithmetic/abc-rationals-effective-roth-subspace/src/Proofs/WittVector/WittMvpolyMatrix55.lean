import Proofs.WittVector.WittMvpolyMatrix66
import Proofs.WittVector.WittMvpolyLinearMapEq
import Foundations.WittVector.WittMvpolyPoly2
section

noncomputable section
namespace aux_sym_4781.AuxNs4098
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

private theorem witt_finsupp_lem {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing
    S] [Algebra K S]
    (x : S) (z : aux_sym_3628 p ι S) (a : aux_sym_87 dep) :
    ev K dep (fun l => WittVector.teichmuller p x * z l) (monomial a 1) =
      x ^ Finsupp.weight (fun v : aux_sym_384 dep => p ^ v.1.2) a * ev K dep z (monomial a 1) := by
  simp only [ev, aeval_monomial, map_one, one_mul, aux_sym_6310.witt_coeff_eq_lem_31, mul_pow, Finsupp.prod,
    Finset.prod_mul_distrib]
  congr 1
  rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun v _ => ?_
  rw [← pow_mul, smul_eq_mul, mul_comm]

private theorem finsupp_eq_lem_9 {ι : Type} {m : ℕ} (a : aux_sym_87 fun _ : ι => m + 1) :
    (Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) a : ℝ) = aux_sym_377 p 1 a * (p :
        ℝ) ^ m := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  induction a using Finsupp.induction_linear with
  | zero => simp [aux_sym_377]
  | add a b ha hb =>
    have h1 : Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) (a + b) =
        Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) a +
          Finsupp.weight (fun v : aux_sym_384 (fun _ : ι => m + 1) => p ^ v.1.2) b := map_add _ _ _
    have h2 : aux_sym_377 p 1 (a + b) = aux_sym_377 p 1 a + aux_sym_377 p 1 b := map_add _ _ _
    rw [h1, h2, Nat.cast_add, ha, hb]
    ring
  | single v k =>
    simp only [aux_sym_377, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, aux_sym_3308, Pi.one_apply, one_mul]
    push_cast
    field_simp
    ring

private theorem witt_ring_hom_lem_21 {ι : Type} {dep : ι → ℕ} {S : Type} [CommRing S] [Algebra K S] (w :
    aux_sym_3628 p ι S)
    (c : WittVector p K) :
    WittVector.map (ev K dep w : AuxStruct4 K dep →+* S) (WittVector.map (C : K →+* AuxStruct4 K dep) c) =
      WittVector.map (algebraMap K S) c := by
  ext n
  simp only [WittVector.map_coeff]
  exact (ev K dep w).commutes (c.coeff n)

theorem of_witt_matrix_lem_3 {m N : ℕ} (A : Matrix (Fin N) (Fin N) (WittVector p K)) {S :
    Type} [CommRing S]
    [Algebra K S] (w z : aux_sym_3628 p (Fin N) S)
    (hw : ∀ l, ∑ j, WittVector.map (algebraMap K S) (A l j) * w j = z l) (P : AuxStruct4 K fun _ : Fin N =>
        m + 1) :
    ev K (fun _ : Fin N => m + 1) w (ev K (fun _ : Fin N => m + 1) (wittMatrixRingHomDef_4 p K m N A) P) =
      ev K (fun _ : Fin N => m + 1) z P := by
  rw [aux_eq_lem_16167 (ev K (fun _ : Fin N => m + 1) w)]
  refine DFunLike.congr_fun (aux_eq_lem_8218 fun l => ?_) P
  show WittVector.truncate (m + 1) (WittVector.map (ev K (fun _ : Fin N => m + 1) w : AuxStruct4 K _ →+* S)
      (∑ j, WittVector.map (C : K →+* AuxStruct4 K fun _ : Fin N => m + 1) (A l j) * aux_sym_3790 p (fun _ : Fin N
          => m + 1) K j)) =
    WittVector.truncate (m + 1) (z l)
  rw [← hw l, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, map_mul, map_mul, witt_ring_hom_lem_21]
  congr 1
  exact witt_lem_63 (K := K) (dep := fun _ : Fin N => m + 1) w j

private theorem witt_alg_hom_eq_of_matrix_lem {N : ℕ} {A B : Matrix (Fin N) (Fin N) (WittVector p K)} (hAB :
    A * B = 1)
    {S : Type} [CommRing S] [Algebra K S] (z : aux_sym_3628 p (Fin N) S) (l : Fin N) :
    ∑ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B j
        k) * z k = z l := by
  have h1 : ∀ j, WittVector.map (algebraMap K S) (A l j) * ∑ k, WittVector.map (algebraMap K S) (B
      j k) * z k =
      ∑ k, WittVector.map (algebraMap K S) (A l j * B j k) * z k := by
    intro j
    simp only [Finset.mul_sum, map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun j _ => h1 j, Finset.sum_comm]
  have h2 : ∀ k, ∑ j, WittVector.map (algebraMap K S) (A l j * B j k) * z k =
      WittVector.map (algebraMap K S) ((A * B) l k) * z k := by
    intro k
    rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
  rw [Finset.sum_congr rfl fun k _ => h2 k, hAB]
  simp [Matrix.one_apply, apply_ite (WittVector.map (algebraMap K S)), ite_mul]
end

theorem aux_lem_27926 : wittPrimeDef := by
  intro p _ K _ N m P γ hP
  have key : ∀ a ∈ P.support,
      (Finsupp.weight (fun v : aux_sym_384 (fun _ : Fin N => m + 1) => p ^ v.1.2) a : ℝ) = γ * (p :
          ℝ) ^ m := by
    intro a ha
    have hd : aux_sym_377 p 1 a = γ := by
      rw [submoduleDef_85, mem_restrictSupport_iff] at hP
      exact hP (Finset.mem_coe.2 ha)
    rw [finsupp_eq_lem_9, hd]
  refine ⟨⌊γ * (p : ℝ) ^ m⌋₊, fun hP0 => ?_, fun S _ _ z x => ?_⟩
  · obtain ⟨a, ha⟩ : P.support.Nonempty := Finset.nonempty_iff_ne_empty.2 (mt support_eq_empty.1
      hP0)
    rw [← key a ha, Nat.floor_natCast]
  · have hW : ∀ a ∈ P.support,
        Finsupp.weight (fun v : aux_sym_384 (fun _ : Fin N => m + 1) => p ^ v.1.2) a = ⌊γ * (p :
            ℝ) ^ m⌋₊ := by
      intro a ha
      rw [← key a ha, Nat.floor_natCast]
    have hz : ∀ a ∈ P.support,
        ev K (fun _ : Fin N => m + 1) (fun i => WittVector.teichmuller p x * z i) (monomial a
            (P.coeff a)) =
          x ^ ⌊γ * (p : ℝ) ^ m⌋₊ * ev K (fun _ : Fin N => m + 1) z (monomial a (P.coeff a)) := by
      intro a ha
      have hm : (monomial a (P.coeff a) : AuxStruct4 K fun _ : Fin N => m +
          1) = P.coeff a • monomial a 1 := by
        rw [smul_monomial, smul_eq_mul, mul_one]
      rw [hm, map_smul, map_smul, witt_finsupp_lem, hW a ha, mul_smul_comm]
    conv_lhs => rw [P.as_sum]
    conv_rhs => rw [P.as_sum]
    rw [map_sum, map_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl hz

theorem aux_lem_6002 : wittMatrixDetDef_2 := by
  intro p _ K _ _ m N aux_sym_1872 aux_sym_6395 S _ _ z P
  have hu : IsUnit aux_sym_1872.det := WittVector.isUnit_of_coeff_zero_ne_zero _ aux_sym_6395
  exact of_witt_matrix_lem_3 aux_sym_1872⁻¹ _ z (witt_alg_hom_eq_of_matrix_lem (Matrix.nonsing_inv_mul aux_sym_1872 hu) z) P

end aux_sym_4781.AuxNs4098
