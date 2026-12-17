import Proofs.Scheme.SchemeNumberFieldMvpoly10
import Proofs.MvPolynomial.MvpolySubfieldComplexIff

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace AuxNs1671.M
open MvPolynomial aux_sym_6671 AuxNs1671.T AuxNs1671.L AuxNs6218
open Finsupp (degree mapDomain)
open aux_sym_9078 (aux_sym_5591 aux_sym_3628)
open aux_sym_9078.F (aux_sym_223 mvpolyComplexCoeffDef_14 aux_sym_4243)
open aux_sym_2832 (Over aux_iff_lem_10 mvpoly_complex_of_subfield_lem_2 mvpoly_complex_of_subfield_lem eval_eq_lem_132 aux_sym_4696 co)
open aux_sym_2832.C (of_mvpoly_subfield_lem_7 aux_lem_1487 aux_sym_1403 eval_eq_of_complex_lem_14 aux_sym_18 aux_lem_29386)
variable {g r M : ℕ} {B : AuxNs6218 g} {𝔲 : aux_sym_2832.Sub r}
theorem _root_.AuxNs5269.aux_lem_8352 {aux_sym_6518 : ℕ} (a : AuxStruct182) : AuxNs5269.auxDef_4306 aux_sym_6518 := fun _ _ _ _ _ D _ _ _ _ _ _ b =>
  ⟨(aux_sym_2838 _ _ _ _ _ _ _ _ _ _ D.model b.model).1, fun x u z v => ⟨fun p =>
    let ⟨p1, p2⟩ := of_complex_lem_609 p (aux_sym_591 (D.model.ne _ v.1) (b.model.ne _ v.2))
    let ⟨γ, c, T, t, e⟩ := (D.sep _ u.1 _ v.1).1 p1
    let ⟨δ, d, e'⟩ := (b.sep _ u.2 _ v.2).1 p2
    ⟨γ, c, δ, d, (T, x.2), (aux_iff_lem_720 a D.symm u).2 ⟨t, rfl⟩, Prod.ext e e'⟩, fun ⟨γ, c, δ, d, y, t, e⟩ =>
    of_complex_lem_365 ((D.sep _ u.1 _ v.1).2 ⟨γ, c, y.1, t.1, congrArg Prod.fst e⟩) ((b.sep _ u.2 _ v.2).2
      ⟨δ, d, (congrArg Prod.snd e).trans (congrArg (aux_sym_47 δ) ((aux_iff_lem_720 a D.symm u).1 t).2)⟩)⟩⟩
theorem _root_.AuxNs5269.aux_sym_7999 {aux_sym_6518 : ℕ} (lb : AuxNs5269.aux_sym_1288 aux_sym_6518) (a : AuxStruct182) (x : AuxStruct44) : AuxNs5269.finrankSubfieldComplexDef aux_sym_6518 := fun g => AuxNs893.AuxNs873.mono (lb.good g) fun M _ ⟨c, 𝒮, hg⟩ r 𝔲 D _ B κ _ θ 𝒯 b => by
  have aux_sym_9404 := a.b.aux_sym_9596 g r M c 𝒮 hg
  obtain ⟨_, m⟩ := (a.b.aux_sym_4840 g r M c 𝒮 hg).1
  obtain ⟨N, hN⟩ := aux_sym_2832.C.aux_eq_lem_16590 D
  have mm : ∀ {γ δ}, aux_sym_2832.AuxNs3229 γ → δ ∈ B.D.aux_sym_5807 3 → ∀ p ∈ B.X r, aux_sym_192 γ δ p ∈ B.X r := fun u v p h =>
    ⟨aux_sym_2832.aux_sym_9938 a.G a.l u h.1, AuxStruct23.aux_sym_9938 x.lv v h.2⟩
  have fwd : ∀ {γ δ}, aux_sym_2832.AuxNs3229 γ → δ ∈ B.D.aux_sym_5807 3 → ∀ f ∈ aux_sym_4243 (AuxNs6218.aux_sym_2838 D.θ θ), ∃ f' ∈ aux_sym_4243 (AuxNs6218.aux_sym_2838 D.θ θ), ∀ p ∈ B.X r,
      f p = 0 ↔ f' (aux_sym_192 γ δ p) = 0 := by
    rintro γ δ u v _ ⟨n, P, hP, -, rfl⟩
    obtain ⟨c, ι, h⟩ := mono a aux_sym_9404 D u
    obtain ⟨G, g1, g2⟩ := aux_sym_378 x b (AuxStruct23.aux_mem_lem_1826 x.lv (AuxStruct23.aux_decl_416 x.lv v))
    refine ⟨_, ⟨_, bind₁ (fun i => C (c i.1) * rename (ι i.1, ·) (G i.2)) P,
      hP.aeval _ fun i => (g1 i.2).rename_isHomogeneous.C_mul _, fun _ => trivial, rfl⟩, fun p w => ?_⟩
    refine (aux_sym_3067 hP (of_complex_lem_365 (h _ w.1) (g2 _ w.2))).symm.trans (Eq.congr_left ((eval_eq_lem_132 _ _ _).trans
      (congrArg (eval · P) (funext fun i => ?_))).symm)
    rw [map_mul, eval_C, aux_sym_5862, mul_assoc]
    exact congrArg _ ((aux_eq_lem_11194 (g1 i.2) _ _ _).trans (by rw [pow_one]; rfl))
  refine ⟨(aux_sym_2838 _ _ _ _ _ _ _ _ _ _ m b.model).1, fun K => ⟨fun W => ⟨fun h => ⟨aux_sym_7737 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2)
    (φ' := fun p => D.θ p.1) (ψ' := fun p => θ p.2) (fun i => monomial (D.α i) 1) .X (fun _ => aux_lem_1487 K _) (mvpoly_complex_of_subfield_lem_2 K)
      (fun p w => ⟨⟨aux_lem_29386 aux_sym_9404 w.1, b.model.ne _ w.2⟩, fun t t0 => ⟨?_, eval_of_complex_lem _ t0⟩⟩) h, fun p w z u => ?_⟩, fun ⟨h, st⟩ =>
      aux_decl_209 a D Prod.fst (ψ := fun p => θ p.2) (fun p w => ⟨w.1, b.model.ne _ w.2⟩) (fun p w T u =>
        ⟨(T, p.2), st p w ((aux_iff_lem_720 a D.symm ((aux_lem_4905.1 h).1 w)).2 ⟨u, rfl⟩), rfl, rfl⟩) h⟩, fun p w => ?_⟩, fun γ u δ v =>
    ⟨fun p z h => ⟨h.1, h.2 ▸ mm u v p h.1⟩, fun p h => ⟨_, h, rfl⟩, fun p h => ⟨_, mm (aux_sym_2832.aux_lem_7420 a.l u) (inv_mem v) p h, by
      simpa only [inv_inv] using (aux_lem_25809 a (aux_sym_2832.aux_lem_7420 a.l u) δ⁻¹ h).symm⟩, fun f h => (fwd u v f h).imp fun f' y =>
        ⟨y.1, fun p z h => h.2 ▸ y.2 p h.1⟩, fun f h => (fwd (aux_sym_2832.aux_lem_7420 a.l u) (inv_mem v) f h).imp fun f' y =>
        ⟨y.1, fun p z h => by rw [h.2, y.2 _ (mm u v p h.1), aux_lem_25809 a u δ h.1]⟩⟩⟩
  · simp only [eval_eq_of_complex_lem_14, one_mul]
    exact aux_sym_2832.C.aux_lem_7989 hN ⟨t, t0, rfl⟩
  · obtain ⟨s, h⟩ := aux_lem_4905.1 h
    obtain ⟨u1, aux_sym_8753⟩ := (aux_iff_lem_720 a D.symm (s w)).1 u
    exact h z ⟨u1.1, aux_sym_8753 ▸ (s w).2⟩ fun f y e => (aux_sym_2832.aux_lem_28813 y (of_complex_lem_365 ((D.sep _ (s w).1 _ u1.1).2 (aux_sym_2832.aux_mem_lem_2483 _ u1))
      ⟨1, one_ne_zero, by rw [aux_sym_8753, one_smul]⟩)).2 (e p w)
  · have e1 : aux_sym_2832.aux_sym_332 K (AuxNs6218.aux_sym_2838 D.θ θ p) = _ := eq_of_complex_lem_473 a.k.hRK (D.model.ne _ w.1) (b.model.ne _ w.2)
    have e2 : aux_sym_2832.aux_sym_332 K (AuxNs6218.aux_sym_2838 (co M) θ p) = _ := eq_of_complex_lem_473 a.k.hRK (aux_lem_29386 aux_sym_9404 w.1) (b.model.ne _ w.2)
    obtain ⟨aux_sym_1323, aux_sym_1492, -, aux_sym_9620⟩ := ((a.b.aux_sym_10487 g r M c 𝒮 hg 𝔲 D).2.1 (aux_sym_4696 K (θ p.2))).2.2 _ w.1
    rw [e1, e2, add_assoc]
    refine ⟨Nat.add_le_add_left aux_sym_1323 _, Nat.add_le_add_left aux_sym_1492 _, fun s => congrArg _ (aux_sym_9620 fun T u => ⟨u.1, ?_⟩)⟩
    rintro _ ⟨n, P, hP, o, rfl⟩
    exact eval_eq_zero_of_mvpoly_complex_lem_23 (φ := fun p : B.P r => co M p.1) (ψ := fun p => θ p.2) (q := (T, p.2)) (s ((aux_iff_lem_720 a D.symm w).2 ⟨u, rfl⟩)) rfl
      (aux_sym_591 (aux_lem_29386 aux_sym_9404 u.1) (b.model.ne _ w.2)) hP o
end AuxNs1671.M
end
