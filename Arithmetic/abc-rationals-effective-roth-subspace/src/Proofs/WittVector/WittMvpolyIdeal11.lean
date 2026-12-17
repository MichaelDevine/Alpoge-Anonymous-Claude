import Proofs.WittVector.WittMvpolyMatrix61

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs896
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def auxDef_6382 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) :
    aux_sym_8528.auxDef_4972 K (m + 1) ι :=
  (aux_sym_8528.wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def coeffDef_29 (x : aux_sym_3628 p ι Ω) (v : aux_sym_384 fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def mvpolyAlgHomFinsetDef_8 (T : Finset ι) (x : aux_sym_3628 p ι Ω) :
    aux_sym_8528.auxDef_4972 K (m + 1) ι →ₐ[K] MvPolynomial (aux_sym_384 fun _ : ι => m + 1) Ω :=
  aeval fun v => if v.1.1 ∈ T then C (coeffDef_29 (m := m) x v) else X v
end Defs

def wittMvpolyPrimeDef_40 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K]
  [CharP K p] [Field Ω] [Algebra K Ω] (ρ : ι → MvPolynomial ι (WittVector p K)) (x : aux_sym_3628 p ι Ω)
  (i l : ι) (j : ℕ) (hj : j < m + 1),
  ev K (fun _ : ι => m + 1) x (pderiv ⟨(l, j), hj⟩ (auxDef_6382 (m := m) ρ i j)) =
    aeval (fun l => (x l).coeff 0) (pderiv l ((ρ i).map WittVector.constantCoeff)) ^ p ^ j

def mvpolyIdealPrimeDef_6 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K Ω ι : Type) [Field K] [Field Ω]
  [Algebra K Ω] [DecidableEq ι] (T : Finset ι) (x : aux_sym_3628 p ι Ω),
  Function.Injective (ev K (fun _ : T => m + 1) fun l => x l) →
  ∀ (G : Set (aux_sym_8528.auxDef_4972 K (m + 1) ι)) (f : aux_sym_8528.auxDef_4972 K (m + 1) ι) (s :
      MvPolynomial (aux_sym_384 fun _ : ι => m + 1) Ω),
    eval (coeffDef_29 x) s ≠ 0 →
    s * mvpolyAlgHomFinsetDef_8 T x f ∈ Ideal.span (mvpolyAlgHomFinsetDef_8 T x '' G) →
    ∃ s' : aux_sym_8528.auxDef_4972 K (m + 1) ι, ev K
        (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def auxDef_447 : Prop := wittMvpolyPrimeDef_40 → mvpolyIdealPrimeDef_6 → auxDef_7407

end aux_sym_4781.aux_sym_9190.AuxNs896
