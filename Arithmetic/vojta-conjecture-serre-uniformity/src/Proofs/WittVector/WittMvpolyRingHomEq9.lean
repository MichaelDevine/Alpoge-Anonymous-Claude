import Proofs.WittVector.WittMvpolySubmodule29

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial

namespace AuxNs5198

theorem witt_lem_55 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι') (l : ι) :
    WittVector.map (algHomDef_104 K n f).toRingHom (aux_sym_3790 p (fun _ : ι => n) K l) = aux_sym_3790 p (fun _ : ι' => n) K (f l) := by
  refine WittVector.ext fun j => ?_
  simp only [WittVector.map_coeff, aux_sym_3790, WittVector.coeff_mk]
  split_ifs with h
  · simp only [algHomDef_104, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    exact rename_X _ _
  · simp

theorem aux_lem_347 (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι ι' : Type} (n : ℕ) (f : ι → ι')
    (a : WittVector p K) :
    WittVector.map (algHomDef_104 K n f).toRingHom (WittVector.map (C : K →+* AuxStruct4 K fun _ : ι => n) a) =
      WittVector.map (C : K →+* AuxStruct4 K fun _ : ι' => n) a := by
  refine WittVector.ext fun j => ?_
  simp [WittVector.map_coeff, algHomDef_104]

end AuxNs5198

theorem aux_lem_10393 : wittMvpolyPrimeDef_28 := by
  intro p _ ι ι' n f P
  induction P using MvPolynomial.induction_on with
  | C a => simp only [rename_C, eval₂_C, AuxNs5198.aux_lem_347]
  | add P Q hP hQ => simp only [map_add, eval₂_add, hP, hQ]
  | mul_X P l hP => simp only [map_mul, rename_X, eval₂_mul, eval₂_X, hP, AuxNs5198.witt_lem_55]

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
