import Proofs.WittVector.WittMvpolyMatrix3

noncomputable section
namespace aux_sym_5167.AuxNs1036
open MvPolynomial aux_sym_4249.AuxNs4096.aux_sym_9450 aux_sym_5167.V aux_sym_5167.V.AuxNs391
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536)
open aux_sym_5167.V.aux_sym_280 (submoduleDef_114 AuxNs1362)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ) {S ι : Type} [CommRing S]

def wittMatrixOptionDef [DecidableEq ι] (x : aux_sym_3628 p ι S) (u₁ : WittVector p S) (e : ι → ℤ) (δ : ℕ) :
    Matrix ι (Option ι) (WittVector p S) :=
  fun l o => o.elim ((δ : WittVector p S) * u₁ * (e l : WittVector p S) * x l) fun l' => if l = l' then x l else 0

def aux_sym_2457 (u₁ : WittVector p S) (e : ι → ℤ) (δ n : ℕ) : aux_sym_3628 p (Option ι) (AuxStruct4 S fun _ : Option ι => m + 1) :=
  let Y := aux_sym_3790 p (fun _ : Option ι => m + 1) S
  let h := (δ : WittVector p _) * WittVector.map C u₁ * Y none
  fun o => o.elim (Y none) fun l => (1 + Y (some l) + (e l : WittVector p _) * h) * wittFinsetSumDef_2 p h (-e l) n - 1
end Defs

def wittPrimeCoeffDef_19 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype ι] [DecidableEq ι] (Q : AuxNs536 K (m + 1) ι) (e : ι → ℤ) (x : aux_sym_3628 p ι S) (u₁ : WittVector p S)
  (I : aux_sym_87 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → index p m Γ I < n →
    (aux_sym_6637 p m x (wittMatrixOptionDef p x u₁ e δ) Q).coeff I = ∑ J ∈ (wittOptionDef_2 p m Q x u₁ e δ n).support,
      (wittOptionDef_2 p m Q x u₁ e δ n).coeff J * (ev K _ (aux_sym_2457 p m u₁ e δ n) (monomial J 1)).coeff I

def wittPrimeCoeffDef_8 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S : Type) [Field K] [CharP K p] [CommRing S] [Algebra K S]
  (u u₁ : WittVector p S), u * u₁ = 1 → ∀ j ≤ m, u.coeff 0 ^ ((2 * j + 1) * p ^ j) * u₁.coeff j ∈
    submoduleDef_114 p K (m + 1) (fun _ : Unit => u) (((2 * j + 1) * p ^ j : ℕ) / p ^ m)

def wittPrimeCoeffDef_5 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ δ n : ℕ) (K S ι : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] (e : ι → ℤ) (u u₁ : WittVector p S) (J I : aux_sym_87 fun _ : Option ι => m + 1), 2 * m + 2 ≤ Γ → δ ≤ 1 → 2 ≤ n →
  u * u₁ = 1 → let M := (ev K _ (aux_sym_2457 p m u₁ e δ n) (monomial J 1)).coeff I
    (M ≠ 0 → index p m Γ J ≤ index p m Γ I) ∧ ∀ a : ℕ, index p m Γ I ≤ index p m Γ J + a →
      u.coeff 0 ^ (δ * a) * M ∈ submoduleDef_114 p K (m + 1) (fun _ : Unit => u) (a / p ^ m)

def auxDef_13250 : Prop := AuxNs312 → wittPrimeCoeffDef_19
def auxDef_5855 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittPrimeCoeffDef_8
def auxDef_352 : Prop := aux_sym_280.wittPrimeDef_11 → AuxNs312 → wittPrimeCoeffDef_8 → wittPrimeCoeffDef_5
def auxDef_9833 : Prop :=
  aux_sym_280.wittPrimeDef_11 → AuxNs6284 → wittPrimeCoeffDef_19 → wittPrimeCoeffDef_5 → wittMatrixPrimeDef_8

end aux_sym_5167.AuxNs1036
