import Mathlib
import Proofs.MvPolynomial.MvpolyMatrixFinrank40
import Proofs.Matrix.MatrixDetFinrankIff2

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.U.AuxStruct4
open aux_sym_6671 aux_sym_6671.AuxStruct54 aux_sym_6671.L Matrix Module

section
variable {D E : AuxStruct54} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def auxDef_13822 {R : Type} (a : aux_sym_3583 E.n R) (i : Fin j) : aux_sym_3583 D.n R := fun k => a (e (i, k))

theorem aux_eq_lem_10543 {R : Type} (a : aux_sym_3583 E.n R) : aux_sym_4729.U.aux_sym_3452 e (auxDef_13822 e a) = a := funext fun k => by simp [aux_sym_4729.U.aux_sym_3452, auxDef_13822]
theorem aux_eq_lem_5073 {R : Type} (p : Fin j → aux_sym_3583 D.n R) : auxDef_13822 e (aux_sym_4729.U.aux_sym_3452 e p) = p :=
  funext fun i => funext fun k => by simp [aux_sym_4729.U.aux_sym_3452, auxDef_13822]

theorem aux_eq_lem_2207 (h : aux_sym_4729.U.aux_sym_4191 e) (R : Type) [CommRing R] (a b : aux_sym_3583 E.n R) (i : Fin j) :
    auxDef_13822 e (ad E.L R a *ᵥ b) i = ad D.L R (auxDef_13822 e a i) *ᵥ auxDef_13822 e b i := by
  have := h.1 R (auxDef_13822 e a) (auxDef_13822 e b)
  rw [aux_eq_lem_10543, aux_eq_lem_10543] at this
  rw [this, aux_eq_lem_5073]

def linearMapDef_31 (R : Type) [CommRing R] (i : Fin j) : aux_sym_3583 E.n R →ₗ[R] aux_sym_3583 D.n R := LinearMap.funLeft R R fun k => e (i, k)
theorem aux_eq_lem_14924 (R : Type) [CommRing R] (i : Fin j) (a : aux_sym_3583 E.n R) : linearMapDef_31 e R i a = auxDef_13822 e a i := rfl
end

section
variable {D : AuxStruct54}
def auxDef_10872 (U : aux_sym_5898 D.n) : aux_sym_5898 D.n where
  carrier := {x | ∀ u ∈ U, ad D.L ℚ x *ᵥ u ∈ U}
  add_mem' := fun {a b} ha hb u hu => by rw [aux_sym_5935, add_mulVec]; exact U.add_mem (ha u hu) (hb u hu)
  zero_mem' := fun u _ => by rw [aux_eq_zero_lem_1359, zero_mulVec]; exact U.zero_mem
  smul_mem' := fun c a ha u hu => by rw [aux_sym_8511, smul_mulVec]; exact U.smul_mem c (ha u hu)

theorem aux_lem_1005 (U : aux_sym_5898 D.n) : D.Sub (auxDef_10872 U) := fun x hx x' hx' u hu => by
  show ad D.L ℚ (ad D.L ℚ x *ᵥ x') *ᵥ u ∈ U
  rw [eq_sub_of_add_eq (aux_sym_211 x x' u).symm]
  exact U.sub_mem (hx _ (hx' u hu)) (hx' _ (hx u hu))

theorem aux_mem_lem_1725 {U : aux_sym_5898 D.n} {y₀ y : aux_sym_3583 D.n ℝ} (hN : D.aux_sym_5787 U y₀) (hy : y ∈ D.aux_sym_179 U y₀) :
    ∀ x ∈ U, ad D.L ℝ y *ᵥ aux_sym_8218 x ∈ aux_sym_4713 U := fun x hx => by
  have h : y = y₀ + (y - y₀) := (add_sub_cancel y₀ y).symm
  rw [h, aux_sym_5935, add_mulVec]
  exact (aux_sym_4713 U).add_mem (hN.2.2 x hx) (aux_lem_13239 hN.2.1 _ hy.2 _ (aux_sym_7515 hx))

theorem aux_lem_21034 {U : aux_sym_5898 D.n} {y₀ y : aux_sym_3583 D.n ℝ} (hN : D.aux_sym_5787 U y₀) (hy : y ∈ D.aux_sym_179 U y₀) : D.aux_sym_5787 U y :=
  ⟨hy.1, hN.2.1, aux_mem_lem_1725 hN hy⟩

theorem mem_of_linear_map_lem_4 {U : aux_sym_5898 D.n} {y₀ y : aux_sym_3583 D.n ℝ} (hN : D.aux_sym_5787 U y₀) (hy : y ∈ D.aux_sym_179 U y₀) (φ : ℝ →ₗ[ℚ] ℚ) :
    φ ∘ y ∈ auxDef_10872 U := fun u hu => by
  rw [← aux_eq_lem_3564]
  exact aux_lem_33201.1 (aux_mem_lem_1725 hN hy u hu) φ

theorem aux_mem_lem_1328 {y : aux_sym_3583 D.n ℝ} : y ∈ aux_sym_4713 (D.aux_decl_364 y) := aux_iff_lem_1676.2 fun _ h => h.2

theorem aux_lem_26795 (y : aux_sym_3583 D.n ℝ) : D.Sub (D.aux_decl_364 y) := aux_lem_26039 fun _ h => h.1

theorem aux_mem_lem_2369 {V : aux_sym_5898 D.n} {w : aux_sym_3583 D.n ℝ} (h : w ∈ aux_sym_4713 V) : aux_sym_135 w ∈ aux_sym_13 V :=
  aux_lem_3956.2 fun φ => aux_lem_33201.1 h (φ.comp Complex.ofRealHom.toRatAlgHom.toLinearMap)

theorem complex_eq_lem_293 {y w : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) :
    D.pm y *ᵥ aux_sym_135 w = (2 : ℂ)⁻¹ • (Complex.I • aux_sym_135 (ad D.L ℝ y *ᵥ w) + aux_sym_135 w) := by
  have h1 : D.aux_sym_905 y *ᵥ aux_sym_135 w = aux_sym_135 (ad D.L ℝ y *ᵥ w) := by rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759]
  have h2 : D.aux_sym_905 y *ᵥ aux_sym_135 (ad D.L ℝ y *ᵥ w) = - aux_sym_135 w := by
    rw [AuxStruct54.aux_sym_905, complex_eq_lem_106, ← eq_of_matrix_lem_759, aux_eq_lem_12914 hy hw]; funext k; simp [aux_sym_135]
  rw [AuxStruct54.pm, smul_mulVec, sub_mulVec, smul_mulVec, pow_two, ← mulVec_mulVec, h1, h2, sub_neg_eq_add]

theorem aux_mem_lem_1411 {V : aux_sym_5898 D.n} {y w : aux_sym_3583 D.n ℝ} (hV : D.aux_sym_5787 V y) (hw : w ∈ aux_sym_4713 V ⊓ D.pp y) : D.pm y *ᵥ aux_sym_135 w ∈ aux_sym_13 V := by
  rw [complex_eq_lem_293 hV.1 hw.2]
  exact (aux_sym_13 V).smul_mem _ ((aux_sym_13 V).add_mem ((aux_sym_13 V).smul_mem _ (aux_mem_lem_2369 (aux_sym_10238 hV.2.2 w hw.1))) (aux_mem_lem_2369 hw.1))

theorem aux_eq_zero_lem_1272 {y w : aux_sym_3583 D.n ℝ} (hy : y ∈ D.X) (hw : w ∈ D.pp y) (h0 : D.pm y *ᵥ aux_sym_135 w = 0) : w = 0 := by
  rw [complex_eq_lem_293 hy hw, smul_eq_zero] at h0
  rcases h0 with h0 | h0
  · norm_num at h0
  · funext k
    have := congrArg (fun v => (v k).re) h0
    simpa [aux_sym_135] using this

theorem finrank_complex_le_of_submodule_lem_4 {V : aux_sym_5898 D.n} {y : aux_sym_3583 D.n ℝ} (hV : D.aux_sym_5787 V y) {S : Submodule ℂ (aux_sym_3583 D.n ℂ)}
    (hS : ∀ w ∈ aux_sym_4713 V ⊓ D.pp y, D.pm y *ᵥ aux_sym_135 w ∈ S) : finrank ℝ ↥(aux_sym_4713 V ⊓ D.pp y) ≤ 2 * finrank ℂ S := by
  let g : aux_sym_3583 D.n ℝ →ₗ[ℝ] aux_sym_3583 D.n ℂ := ((D.pm y).mulVecLin.restrictScalars ℝ).comp (LinearMap.pi fun i => Complex.ofRealAm.toLinearMap.comp (LinearMap.proj i))
  have hg : ∀ w, g w = D.pm y *ᵥ aux_sym_135 w := fun _ => rfl
  let f : ↥(aux_sym_4713 V ⊓ D.pp y) →ₗ[ℝ] ↥(S.restrictScalars ℝ) :=
    LinearMap.codRestrict _ (g.comp (aux_sym_4713 V ⊓ D.pp y).subtype) fun w => by
      show g w.1 ∈ S
      rw [hg]; exact hS w.1 w.2
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun a ha => by
    have h0 : g a.1 = 0 := congrArg Subtype.val ha
    rw [hg] at h0
    exact Subtype.ext (aux_eq_zero_lem_1272 hV.1 a.2.2 h0)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  have h2 : finrank ℝ ↥(S.restrictScalars ℝ) = 2 * finrank ℂ S := by
    rw [← Module.finrank_mul_finrank ℝ ℂ ↥(S.restrictScalars ℝ), Complex.finrank_real_complex,
      (Submodule.restrictScalarsEquiv ℝ ℂ (aux_sym_3583 D.n ℂ) S).finrank_eq]
  omega
end

section
variable {D E : AuxStruct54} {j : ℕ} (e : Fin j × Fin D.n ≃ Fin E.n)

def comapIInfDef_2 (U : aux_sym_5898 D.n) (p : Fin j → aux_sym_3583 D.n ℝ) : aux_sym_5898 E.n :=
  (⨅ i, ((D.aux_decl_364 (p i) ⊓ auxDef_10872 U).comap (linearMapDef_31 e ℚ i))) ⊓ ⨅ i, ⨅ i', U.comap (linearMapDef_31 e ℚ i - linearMapDef_31 e ℚ i')

theorem aux_iff_lem_1515 {U : aux_sym_5898 D.n} {p : Fin j → aux_sym_3583 D.n ℝ} {a : aux_sym_3583 E.n ℚ} : a ∈ comapIInfDef_2 e U p ↔
    (∀ i, auxDef_13822 e a i ∈ D.aux_decl_364 (p i) ∧ auxDef_13822 e a i ∈ auxDef_10872 U) ∧ ∀ i i', auxDef_13822 e a i - auxDef_13822 e a i' ∈ U := by
  simp only [comapIInfDef_2, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, LinearMap.sub_apply, aux_eq_lem_14924]

theorem aux_lem_3094 (hP : aux_sym_4729.U.aux_sym_4191 e) (U : aux_sym_5898 D.n) (p : Fin j → aux_sym_3583 D.n ℝ) : E.Sub (comapIInfDef_2 e U p) := by
  intro a ha b hb
  rw [aux_iff_lem_1515] at ha hb ⊢
  refine ⟨fun i => ?_, fun i i' => ?_⟩ <;> simp only [aux_eq_lem_2207 e hP]
  · exact ⟨aux_lem_26795 _ _ (ha.1 i).1 _ (hb.1 i).1, aux_lem_1005 U _ (ha.1 i).2 _ (hb.1 i).2⟩
  · have e1 : ad D.L ℚ (auxDef_13822 e a i) *ᵥ auxDef_13822 e b i - ad D.L ℚ (auxDef_13822 e a i') *ᵥ auxDef_13822 e b i' =
        ad D.L ℚ (auxDef_13822 e a i - auxDef_13822 e a i') *ᵥ auxDef_13822 e b i + ad D.L ℚ (auxDef_13822 e a i') *ᵥ (auxDef_13822 e b i - auxDef_13822 e b i') := by
      rw [aux_sym_6328, sub_mulVec, mulVec_sub]; abel
    rw [e1, aux_eq_lem_10312 (auxDef_13822 e a i - auxDef_13822 e a i')]
    exact U.add_mem (U.neg_mem ((hb.1 i).2 _ (ha.2 i i'))) ((ha.1 i').2 _ (hb.2 i i'))

theorem aux_mem_lem_1312 {U : aux_sym_5898 D.n} {y₀ : aux_sym_3583 D.n ℝ} {p : Fin j → aux_sym_3583 D.n ℝ} (hN : D.aux_sym_5787 U y₀) (hw : ∀ i, p i ∈ D.aux_sym_179 U y₀) :
    aux_sym_4729.U.aux_sym_3452 e p ∈ aux_sym_4713 (comapIInfDef_2 e U p) := by
  refine aux_lem_33201.2 fun φ => (aux_iff_lem_1515 e).2 ?_
  have s : ∀ i, auxDef_13822 e (φ ∘ aux_sym_4729.U.aux_sym_3452 e p) i = φ ∘ p i := fun i => by
    funext k; simp [auxDef_13822, aux_sym_4729.U.aux_sym_3452]
  simp only [s]
  refine ⟨fun i => ⟨aux_lem_33201.1 aux_mem_lem_1328 φ, mem_of_linear_map_lem_4 hN (hw i) φ⟩, fun i i' => ?_⟩
  have m : p i - p i' ∈ aux_sym_4713 U := by
    have := (aux_sym_4713 U).sub_mem (hw i).2 (hw i').2
    rwa [sub_sub_sub_cancel_right] at this
  have := aux_lem_33201.1 m φ
  convert this using 1
  funext k; simp

theorem finrank_sum_le_lem (hP : aux_sym_4729.U.aux_sym_4191 e) (hj : 0 < j) {U : aux_sym_5898 D.n} {y₀ : aux_sym_3583 D.n ℝ} {p : Fin j → aux_sym_3583 D.n ℝ}
    (hN : D.aux_sym_5787 U y₀) (hw : ∀ i, p i ∈ D.aux_sym_179 U y₀) :
    finrank ℝ ↥(aux_sym_4713 (comapIInfDef_2 e U p) ⊓ E.pp (aux_sym_4729.U.aux_sym_3452 e p)) ≤
      D.n + ∑ i, finrank ℝ ↥(aux_sym_4713 (U ⊓ D.aux_decl_364 (p i)) ⊓ D.pp (p i)) := by
  set W := aux_sym_4713 (comapIInfDef_2 e U p) ⊓ E.pp (aux_sym_4729.U.aux_sym_3452 e p)
  let i₀ : Fin j := ⟨0, hj⟩
  let Ψ : ↥W →ₗ[ℝ] aux_sym_3583 D.n ℝ := (linearMapDef_31 e ℝ i₀).comp W.subtype
  have hK : ∀ w : ↥(LinearMap.ker Ψ), ∀ i, auxDef_13822 e w.1.1 i ∈ aux_sym_4713 (U ⊓ D.aux_decl_364 (p i)) ⊓ D.pp (p i) := by
    intro w i
    have h0 : auxDef_13822 e w.1.1 i₀ = 0 := LinearMap.mem_ker.1 w.2
    constructor
    · refine aux_lem_33201.2 fun φ => ?_
      have m := (aux_iff_lem_1515 e).1 (aux_lem_33201.1 w.1.2.1 φ)
      have z : auxDef_13822 e (φ ∘ w.1.1) i₀ = 0 := by
        show φ ∘ auxDef_13822 e w.1.1 i₀ = 0
        rw [h0]; funext k; exact φ.map_zero
      have := m.2 i i₀
      rw [z, sub_zero] at this
      exact ⟨this, (m.1 i).1⟩
    · obtain ⟨z, hz⟩ := LinearMap.mem_range.1 w.1.2.2
      refine LinearMap.mem_range.2 ⟨auxDef_13822 e z i, ?_⟩
      rw [← hz]
      simp only [mulVecLin_apply]
      rw [aux_eq_lem_2207 e hP, aux_eq_lem_5073]
  let Θ : ↥(LinearMap.ker Ψ) →ₗ[ℝ] (∀ i, ↥(aux_sym_4713 (U ⊓ D.aux_decl_364 (p i)) ⊓ D.pp (p i))) :=
    LinearMap.pi fun i => LinearMap.codRestrict _ ((linearMapDef_31 e ℝ i).comp (W.subtype.comp (LinearMap.ker Ψ).subtype))
      fun w => hK w i
  have inj : Function.Injective Θ := (injective_iff_map_eq_zero Θ).2 fun w hw => by
    have h1 : ∀ i, auxDef_13822 e w.1.1 i = 0 := fun i => congrArg Subtype.val (congrFun hw i)
    have h2 : w.1.1 = 0 := by
      rw [← aux_eq_lem_10543 e w.1.1]; funext k; simp [aux_sym_4729.U.aux_sym_3452, h1]
    exact Subtype.ext (Subtype.ext h2)
  have h1 := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi_fintype] at h1
  have h2 := LinearMap.finrank_range_add_finrank_ker Ψ
  have h3 : finrank ℝ ↥(LinearMap.range Ψ) ≤ D.n := (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  omega
end

theorem aux_lem_6572 : aux_sym_4729.U.AuxStruct134 := by
  intro D E j e _ hP U y₀ p hN hw
  show finrank ℝ ↥(aux_sym_4713 (E.aux_decl_364 (aux_sym_4729.U.aux_sym_3452 e p)) ⊓ E.pp (aux_sym_4729.U.aux_sym_3452 e p)) / 2 ≤ _
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hE : E.n = 0 := by simpa using (Fintype.card_congr e).symm
    have := Submodule.finrank_le (aux_sym_4713 (E.aux_decl_364 (aux_sym_4729.U.aux_sym_3452 e p)) ⊓ E.pp (aux_sym_4729.U.aux_sym_3452 e p))
    rw [Module.finrank_fin_fun] at this
    omega
  · have hmt : E.aux_decl_364 (aux_sym_4729.U.aux_sym_3452 e p) ≤ comapIInfDef_2 e U p := sInf_le ⟨aux_lem_3094 e hP U p, aux_mem_lem_1312 e hN hw⟩
    have a1 : finrank ℝ ↥(aux_sym_4713 (E.aux_decl_364 (aux_sym_4729.U.aux_sym_3452 e p)) ⊓ E.pp (aux_sym_4729.U.aux_sym_3452 e p)) ≤
        finrank ℝ ↥(aux_sym_4713 (comapIInfDef_2 e U p) ⊓ E.pp (aux_sym_4729.U.aux_sym_3452 e p)) :=
      Submodule.finrank_mono (inf_le_inf_right _ (aux_sym_2070.2 hmt))
    have a2 := finrank_sum_le_lem e hP hj hN hw
    have a3 : ∀ i, finrank ℝ ↥(aux_sym_4713 (U ⊓ D.aux_decl_364 (p i)) ⊓ D.pp (p i)) ≤
        2 * finrank ℂ ↥(D.slice U (p i) ⊓ D.slice (D.aux_decl_364 (p i)) (p i)) := fun i => by
      have hV : D.aux_sym_5787 (U ⊓ D.aux_decl_364 (p i)) (p i) := aux_lem_24833 (aux_lem_21034 hN (hw i)) (aux_lem_4423 (aux_lem_32166 (hw i).1))
      refine finrank_complex_le_of_submodule_lem_4 hV fun w hw' => ?_
      have m := aux_mem_lem_1411 hV hw'
      rw [aux_eq_lem_4102] at m
      exact ⟨⟨m.1, LinearMap.mem_range.2 ⟨aux_sym_135 w, rfl⟩⟩, ⟨m.2, LinearMap.mem_range.2 ⟨aux_sym_135 w, rfl⟩⟩⟩
    have aux_sym_6438 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => a3 i
    rw [← Finset.mul_sum] at aux_sym_6438
    omega

end aux_sym_4729.U.AuxStruct4
