import Proofs.MvPolynomial.MvpolyAlgHomComplex9
noncomputable section
namespace aux_sym_5167.aux_sym_7037
namespace AuxNs1076
open MvPolynomial AuxNs6291
open scoped Classical

section
variable (hD : MvpolyComplexAevalStruct) (hT : MvpolyMatrixDetStruct2) (h_step_28935 : auxDef_4562) (hP : MvpolyComplexCoeffStruct) (hR : aux_sym_96)
variable {Γ : AuxStruct121} {C : ∀ π, Γ.X π → AuxNs3853}
include hD hT h_step_28935 hP hR

theorem aux_lem_14275 (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) :
    AuxNs3672 Γ C fun π x => φ π x + ψ π x := by
  obtain ⟨D, aux_sym_8498, h_step_9062, h_step_234⟩ := aux_sym_5639 hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, aux_sym_7413, he⟩ := hφ.1
  obtain ⟨e', h_step_16665, aux_sym_7719⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, aux_sym_7413.add h_step_16665, fun π x =>
    ((h_step_28935 ℂ _).add _ _).trans (Nat.add_le_add (he π x) (aux_sym_7719 π x))⟩, ?_⟩
  have aux_sym_2909 := hC.pull (auxDef_3388 Γ)
  have h_step_32041 : AuxNs5212 fun p => D ((auxDef_3388 Γ).par p) := aux_sym_8498.comp (auxDef_3388 Γ).aux_sym_939
  have v1 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := of_complex_lem_857 (hD.var (Γ := aux_sym_3464 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := of_complex_lem_857 (hD.var (Γ := aux_sym_3464 Γ) fun _ => Bool × B) fun _ w => (false, w)
  have aux_sym_3879 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x => x.1.2 := AuxNs3301.pull (hD.var _) (Hom.auxDef_9289 (aux_sym_3464 Γ) _)
  have aux_sym_918 := of_complex_lem_503 hD hP h_step_32041 v1 true
  have aux_sym_4884 := of_complex_lem_503 hD hP h_step_32041 v1 false
  have aux_sym_3199 := of_complex_lem_503 hD hP h_step_32041 v2 true
  have aux_sym_6486 := of_complex_lem_503 hD hP h_step_32041 v2 false
  have Z := fun {r} (hr : AuxNs189 (auxDef_8203 Γ) r) => aeval_eq_zero_lem_27 hD hT hP aux_sym_2909 hr
  refine AuxNs111.congr (exists_of_complex_lem_4 hD (Γ := aux_sym_3464 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).aux_sym_241 (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).aux_sym_241 (D p.1) (fun w => v (false, w)) ∧
      ¬aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) fun m => v (true, false, m)) = 0 ∧
      ¬aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) fun m => v (false, false, m)) = 0 ∧
      aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) (fun m => v (true, true, m)) * aux_sym_5331 (D p.1) (fun m => v (false, false, m)) +
        aux_sym_5331 (D p.1) (fun m => v (false, true, m)) * aux_sym_5331 (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) (fun m => v (true, false, m)) * aux_sym_5331 (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).aux_sym_241 p.2 x.2)
    (hD.and (eq_of_complex_lem_1088 hD (hφ.pull (auxDef_3388 Γ)) h_step_32041 v1) (hD.and (eq_of_complex_lem_1088 hD (hψ.pull (auxDef_3388 Γ)) h_step_32041 v2)
      (hD.and (hD.not (Z aux_sym_4884)) (hD.and (hD.not (Z aux_sym_6486))
        (aeval_lem_7 hD hT hP aux_sym_2909 (aux_lem_27880 hT (aux_lem_28326 hT aux_sym_918 aux_sym_6486) (aux_lem_28326 hT aux_sym_3199 aux_sym_4884)) (aux_lem_28326 hT aux_sym_4884 aux_sym_6486)
          (of_complex_lem_503 hD hP (AuxNs5212.snd AuxNs5212.id') aux_sym_3879 true) (of_complex_lem_503 hD hP (AuxNs5212.snd AuxNs5212.id') aux_sym_3879 false))))))) fun p x => ?_
  show φ p.1 x.1 + ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, aux_sym_7014, aux_sym_619⟩ := complex_aeval_ne_zero_lem hR hP (hn p.1 x.1) (h_step_9062 p.1 x.1) (h_step_234 p.1 x.1)
    refine ⟨v, e1, e2, aux_sym_7014, aux_sym_619, ?_⟩
    rw [← h, e1, e2, AuxNs3853.aux_sym_241, AuxNs3853.aux_sym_241, eq_comm, aux_iff_lem_1024 aux_sym_7014 aux_sym_619]
    simp only [map_add, map_mul]
  · rintro ⟨v, e1, e2, aux_sym_7014, aux_sym_619, h⟩
    rw [e1, e2, AuxNs3853.aux_sym_241, AuxNs3853.aux_sym_241, aux_iff_lem_1024 aux_sym_7014 aux_sym_619, ← h]
    simp only [map_add, map_mul]

theorem aux_lem_9560 (hC : AuxNs4528 Γ C) {φ ψ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) (hψ : AuxNs3672 Γ C ψ) :
    AuxNs3672 Γ C fun π x => φ π x * ψ π x := by
  obtain ⟨D, aux_sym_8498, h_step_9062, h_step_234⟩ := aux_sym_5639 hD hT hP hR hC hφ hψ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, aux_sym_7413, he⟩ := hφ.1
  obtain ⟨e', h_step_16665, aux_sym_7719⟩ := hψ.1
  refine ⟨⟨fun π => e π + e' π, aux_sym_7413.add h_step_16665, fun π x =>
    ((h_step_28935 ℂ _).mul _ _).trans (Nat.add_le_add (he π x) (aux_sym_7719 π x))⟩, ?_⟩
  have aux_sym_2909 := hC.pull (auxDef_3388 Γ)
  have h_step_32041 : AuxNs5212 fun p => D ((auxDef_3388 Γ).par p) := aux_sym_8498.comp (auxDef_3388 Γ).aux_sym_939
  have v1 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := of_complex_lem_857 (hD.var (Γ := aux_sym_3464 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have v2 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x w => x.2 (false, w) := of_complex_lem_857 (hD.var (Γ := aux_sym_3464 Γ) fun _ => Bool × B) fun _ w => (false, w)
  have aux_sym_3879 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x => x.1.2 := AuxNs3301.pull (hD.var _) (Hom.auxDef_9289 (aux_sym_3464 Γ) _)
  have aux_sym_918 := of_complex_lem_503 hD hP h_step_32041 v1 true
  have aux_sym_4884 := of_complex_lem_503 hD hP h_step_32041 v1 false
  have aux_sym_3199 := of_complex_lem_503 hD hP h_step_32041 v2 true
  have aux_sym_6486 := of_complex_lem_503 hD hP h_step_32041 v2 false
  refine AuxNs111.congr (exists_of_complex_lem_4 hD (Γ := aux_sym_3464 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).aux_sym_241 (D p.1) (fun w => v (true, w)) ∧
      ψ p.1 x.1 = (C p.1 x.1).aux_sym_241 (D p.1) (fun w => v (false, w)) ∧
      aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) (fun m => v (true, true, m)) * aux_sym_5331 (D p.1) (fun m => v (false, true, m))) /
      aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) (fun m => v (true, false, m)) * aux_sym_5331 (D p.1) (fun m => v (false, false, m))) =
        (C p.1 x.1).aux_sym_241 p.2 x.2)
    (hD.and (eq_of_complex_lem_1088 hD (hφ.pull (auxDef_3388 Γ)) h_step_32041 v1) (hD.and (eq_of_complex_lem_1088 hD (hψ.pull (auxDef_3388 Γ)) h_step_32041 v2)
        (aeval_lem_7 hD hT hP aux_sym_2909 (aux_lem_28326 hT aux_sym_918 aux_sym_3199) (aux_lem_28326 hT aux_sym_4884 aux_sym_6486)
          (of_complex_lem_503 hD hP (AuxNs5212.snd AuxNs5212.id') aux_sym_3879 true) (of_complex_lem_503 hD hP (AuxNs5212.snd AuxNs5212.id') aux_sym_3879 false))))) fun p x => ?_
  show φ p.1 x.1 * ψ p.1 x.1 = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, e2, -, -⟩ := complex_aeval_ne_zero_lem hR hP (hn p.1 x.1) (h_step_9062 p.1 x.1) (h_step_234 p.1 x.1)
    refine ⟨v, e1, e2, ?_⟩
    rw [← h, e1, e2, AuxNs3853.aux_sym_241, AuxNs3853.aux_sym_241, div_mul_div_comm]
    simp only [map_mul]
  · rintro ⟨v, e1, e2, h⟩
    rw [e1, e2, AuxNs3853.aux_sym_241, AuxNs3853.aux_sym_241, div_mul_div_comm, ← h]
    simp only [map_mul]

theorem aux_lem_13933 (hC : AuxNs4528 Γ C) {φ : ∀ π x, (C π x).K} (hφ : AuxNs3672 Γ C φ) : AuxNs3672 Γ C fun π x => (φ π x)⁻¹ := by
  obtain ⟨D, aux_sym_8498, h_step_9062, -⟩ := aux_sym_5639 hD hT hP hR hC hφ hφ
  have hn := hC.1.choose_spec.2
  obtain ⟨e, aux_sym_7413, he⟩ := hφ.1
  refine ⟨⟨e, aux_sym_7413, fun π x => ((h_step_28935 ℂ _).inv _).trans_le (he π x)⟩, ?_⟩
  have aux_sym_2909 := hC.pull (auxDef_3388 Γ)
  have h_step_32041 : AuxNs5212 fun p => D ((auxDef_3388 Γ).par p) := aux_sym_8498.comp (auxDef_3388 Γ).aux_sym_939
  have v1 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x w => x.2 (true, w) := of_complex_lem_857 (hD.var (Γ := aux_sym_3464 Γ) fun _ => Bool × B) fun _ w => (true, w)
  have aux_sym_3879 : AuxNs3301 (auxDef_8203 Γ) (fun _ => B) fun _ x => x.1.2 := AuxNs3301.pull (hD.var _) (Hom.auxDef_9289 (aux_sym_3464 Γ) _)
  refine AuxNs111.congr (exists_of_complex_lem_4 hD (Γ := aux_sym_3464 Γ) (W := fun _ => Bool × B) (R := fun p x v => φ p.1 x.1 = (C p.1 x.1).aux_sym_241 (D p.1) (fun w => v (true, w)) ∧
      aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) (fun m => v (true, false, m))) /
      aeval (C p.1 x.1).z (aux_sym_5331 (D p.1) (fun m => v (true, true, m))) = (C p.1 x.1).aux_sym_241 p.2 x.2)
    (hD.and (eq_of_complex_lem_1088 hD (hφ.pull (auxDef_3388 Γ)) h_step_32041 v1)
        (aeval_lem_7 hD hT hP aux_sym_2909 (of_complex_lem_503 hD hP h_step_32041 v1 false) (of_complex_lem_503 hD hP h_step_32041 v1 true)
          (of_complex_lem_503 hD hP (AuxNs5212.snd AuxNs5212.id') aux_sym_3879 true) (of_complex_lem_503 hD hP (AuxNs5212.snd AuxNs5212.id') aux_sym_3879 false)))) fun p x => ?_
  show (φ p.1 x.1)⁻¹ = _ ↔ _
  constructor
  · intro h
    obtain ⟨v, e1, -⟩ := complex_aeval_ne_zero_lem hR hP (hn p.1 x.1) (h_step_9062 p.1 x.1) (h_step_9062 p.1 x.1)
    refine ⟨v, e1, ?_⟩
    rw [← h, e1, AuxNs3853.aux_sym_241, inv_div]
  · rintro ⟨v, e1, h⟩
    rw [e1, AuxNs3853.aux_sym_241, inv_div, ← h]

end
end AuxNs1076
end aux_sym_5167.aux_sym_7037

