module
public import Proofs.WittVector.WittMvpolyMatrix23

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V.aux_sym_7037
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 wittMvpolyRingHomDef)
open aux_sym_5167.aux_sym_10678.Core (AuxNs4661)

section Defs
variable {p : ℕ} [Fact p.Prime] {m : ℕ} {K Ω ι : Type} [Field K] [Field Ω] [Algebra K Ω]
  [DecidableEq ι]

def auxDef_6382 (ρ : ι → MvPolynomial ι (WittVector p K)) (i : ι) (j : ℕ) : AuxNs536 K (m + 1) ι :=
  (wittMvpolyRingHomDef p K (aux_sym_3790 p (fun _ : ι => m + 1) K) (ρ i)).coeff j

def coeffDef_29 (x : aux_sym_3628 p ι Ω) (v : aux_sym_384 fun _ : ι => m + 1) : Ω := (x v.1.1).coeff v.1.2

def mvpolyAlgHomFinsetDef_8 (T : Finset ι) (x : aux_sym_3628 p ι Ω) :
    AuxNs536 K (m + 1) ι →ₐ[K] MvPolynomial (aux_sym_384 fun _ : ι => m + 1) Ω :=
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
  ∀ (G : Set (AuxNs536 K (m + 1) ι)) (f : AuxNs536 K (m + 1) ι) (s : MvPolynomial (aux_sym_384 fun _ : ι => m + 1) Ω),
    eval (coeffDef_29 x) s ≠ 0 →
    s * mvpolyAlgHomFinsetDef_8 T x f ∈ Ideal.span (mvpolyAlgHomFinsetDef_8 T x '' G) →
    ∃ s' : AuxNs536 K (m + 1) ι, ev K (fun _ : ι => m + 1) x s' ≠ 0 ∧ s' * f ∈ Ideal.span G

def auxDef_447 : Prop := wittMvpolyPrimeDef_40 → mvpolyIdealPrimeDef_6 → auxDef_7407

end aux_sym_5167.V.AuxNs391
