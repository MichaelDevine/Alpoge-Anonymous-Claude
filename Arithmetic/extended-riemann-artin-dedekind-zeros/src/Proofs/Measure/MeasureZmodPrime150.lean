module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasurableMeasureZmod20
import Proofs.Measure.MeasureMatrixRingHom4
import Proofs.Measure.MeasureZmodLog11
import Proofs.Measure.MeasureFinsetCard2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.MeasureZmodNs22
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

theorem coprime_of_prime_lem_3 {P a k : ℕ} (hP : P.Prime) (hk : k ≤ a) (ha : a < P) (n : ℕ) :
    Nat.Coprime (a.choose k) (P ^ n) := by
  apply Nat.Coprime.pow_right
  rw [Nat.coprime_comm, hP.coprime_iff_not_dvd]
  intro h
  have hfac : a.choose k ∣ a.factorial :=
    Dvd.intro (k.factorial * (a - k).factorial) (by rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hk])
  have := (hP.dvd_factorial).1 (h.trans hfac)
  omega

def auxDef_8393 (m k : ℕ) : Fin (m + 1) ≃ {a : Fin (m + k + 1) // k ≤ (a : ℕ)} where
  toFun l := ⟨⟨(l : ℕ) + k, by have := l.isLt; omega⟩, by simp⟩
  invFun a := ⟨(a.1 : ℕ) - k, by have := a.1.isLt; omega⟩
  left_inv l := by ext; simp
  right_inv a := by
    apply Subtype.ext
    apply Fin.ext
    have := a.2
    simp only
    omega

theorem of_zmod_lem_255 {P : Nat.Primes} {n m k : ℕ} (hP : m + k < (P : ℕ))
    {E : aux_sym_1797 → Unit × Fin (m + k + 1) → ZMod ((P : ℕ) ^ n)} (hE : AuxNs2909 E) : AuxNs2909 (zmodDef_229 k m E) := by
  have h1 := AuxNs4769.of_zmod_lem_126 hE
  have h2 := aux_lem_9246 (e := fun (a : Fin (m + k + 1)) ω => E ω ((), a)) h1 fun a => k ≤ (a : ℕ)
  have h3 := aux_sym_1069.aux_sym_9113 h2
  let u : Fin (m + 1) → (ZMod ((P : ℕ) ^ n))ˣ := fun l =>
    ZMod.unitOfCoprime (((l : ℕ) + k).choose k)
      (coprime_of_prime_lem_3 P.2 (by omega) (by have := l.isLt; omega) n)
  let e : ({a : Fin (m + k + 1) // k ≤ (a : ℕ)} → ZMod ((P : ℕ) ^ n)) ≃
      (Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) :=
    ((auxDef_8393 m k).symm.arrowCongr (Equiv.refl _)).trans
      ((Equiv.piCongrRight fun l : Fin (m + 1) => Units.mulLeft (u l)).trans
        ((Equiv.uniqueProd (Fin (m + 1)) Unit).symm.arrowCongr (Equiv.refl _)))
  have h4 := aux_sym_4249.AuxNs1028.AuxNs1232.aux_lem_17925 h3 e
  convert h4 using 1
  funext o α
  obtain ⟨⟨⟩, l⟩ := α
  have hl : (l : ℕ) + k ≤ m + k := by have := l.isLt; omega
  simp [zmodDef_229, aux_sym_305.aux_sym_60, hl, e, u, auxDef_8393, Equiv.uniqueProd]

theorem zmod_of_nnreal_lem_10 {w : aux_sym_9833.AuxNs1686} (n : ℕ) (ϖ : ℝ≥0) {r m k : ℕ} (aux_sym_1068 : m + k = r) (g : aux_sym_6503) {f : ℕ → ℕ}
    (aux_sym_875 : ∀ i, f i ≤ n) (P : Nat.Primes) (hP : r < (P : ℕ)) :
    Eqv (fun E : aux_sym_1797 → Unit × Fin (r + 1) → ZMod ((P : ℕ) ^ n) => aux_sym_10693 (w := w) n ϖ m k g f P (zmodDef_229 k m E)) := by
  subst aux_sym_1068
  intro γ E hE
  exact AuxNs4769.of_nnreal_lem_228 (w := w) n ϖ m k g aux_sym_875 P γ (zmodDef_229 k m E) (of_zmod_lem_255 hP hE)

end aux_sym_10207.aux_sym_142.MeasureZmodNs22
