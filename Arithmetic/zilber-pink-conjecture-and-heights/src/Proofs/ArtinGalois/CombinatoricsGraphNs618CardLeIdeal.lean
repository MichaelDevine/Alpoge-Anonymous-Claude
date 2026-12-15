module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618IdealPrimeMem
public import Proofs.CoreArithmetic.FieldCoreArithmeticLePart8
public import Proofs.ArtinGalois.CombinatoricsGraphNs618StableArtinGalois2694
public import Proofs.ArtinGalois.FieldIdealZmod

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField ENNReal
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem card_le_of_ideal_prime_lem (P : Nat.Primes) (s : Finset (CoreArithmeticNs226 L)) (hs : ∀ p ∈ s, p.1.P = P)
    (𝔓 : Ideal (𝓞 L)) : (s.filter (fun p => p.1.prime_eventually_lem = 𝔓)).card ≤ idealNormIdealIdealDef L P 𝔓 := by
  classical
  rcases (s.filter (fun p => p.1.prime_eventually_lem = 𝔓)).eq_empty_or_nonempty with he | ⟨⟨⟨P₀, ι₀⟩, hg₀⟩, hp₀⟩
  · rw [he]
    exact Nat.zero_le _
  rw [Finset.mem_filter] at hp₀
  obtain ⟨h_step_hyp_30158, hk⟩ := hp₀
  have hP₀ : P₀ = P := hs _ h_step_hyp_30158
  subst hP₀
  change RingHom.ker ι₀ = 𝔓 at hk
  subst hk
  haveI : Fact (P₀ : ℕ).Prime := ⟨P₀.2⟩
  let g : Fin ((RingHom.ker ι₀).inertiaDeg ℤ) → Pair (𝓞 L) := fun i =>
    ⟨P₀, (iterateFrobenius (PrimeZmodPrimeStruct P₀) (P₀ : ℕ) i).comp ι₀⟩
  have h1 : (s.filter (fun p => p.1.prime_eventually_lem = RingHom.ker ι₀)).card ≤ (Finset.univ.image g).card := by
    refine Finset.card_le_card_of_injOn (fun p => p.1) ?_ ?_
    · intro p hp
      rcases p with ⟨⟨P', ι⟩, hg⟩
      simp only [Finset.mem_coe, Finset.mem_filter] at hp
      obtain ⟨hps, hk'⟩ := hp
      have hP' : P' = P₀ := hs _ hps
      subst hP'
      change RingHom.ker ι = RingHom.ker ι₀ at hk'
      have hm : ι ∈ {ι' : 𝓞 L →+* AlgebraicClosure (ZMod (P' : ℕ)) | RingHom.ker ι' = RingHom.ker ι₀} := hk'
      rw [abs_zmod_eq_lem_16 (P' : ℕ) ι₀] at hm
      obtain ⟨i, hi⟩ := hm
      simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, congrArg (Pair.mk P') hi⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
  have h2 : (Finset.univ.image g).card ≤ (RingHom.ker ι₀).inertiaDeg ℤ :=
    Finset.card_image_le.trans (by simp)
  obtain ⟨hmax, hlo⟩ := ideal_prop_of_zmod_lem (L := L) (P₀ : ℕ) ι₀
  have h3 : idealNormIdealIdealDef L P₀ (RingHom.ker ι₀) = (RingHom.ker ι₀).inertiaDeg ℤ := by
    unfold idealNormIdealIdealDef
    rw [← Ideal.natAbs_pow_inertiaDeg ((P₀ : ℕ) : ℤ) (RingHom.ker ι₀), Int.natAbs_natCast,
      Nat.log_pow P₀.2.one_lt]
  rw [h3]
  exact h1.trans h2

theorem matrix_mem_of_prime_lem (P : Nat.Primes) (p : CoreArithmeticNs226 L) (hp : p.1.P = P) : ((P : ℕ) : 𝓞 L) ∈ p.1.prime_eventually_lem := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  exact prime_mem_lem_20 ι

theorem artin_galois_eq_of_matrix_lem_64 (p : CoreArithmeticNs226 L) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L))
    (S : h.W.M.Sub κ) :
    (idealNormIdealIdealDef L p.1.P p.1.prime_eventually_lem : ℝ≥0∞) * (h.artinGaloisDef_1204 p).tau_2 t S =
      (h.A.pl p.1.P).T.rel (h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ' (S.map (toF t))) ⊓ (h.artinGaloisDef_276 p).u κ')
        (matrixMatrixDef_244 (h.A.pl p.1.P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 p.1.P (h.e κ S)) ⊓ (h.artinGaloisDef_276 p).u κ') := by
  classical
  have hT : (h.A.pl p.1.P).T.MatrixLinearNs p.1.P := h.matrix_eq_of_prime_lem_10 p.1.P
  have hB := (h.A.prop_fld_224 p.1.P (h.e κ S)).1
  have hBs := h.artin_galois_prop_of_prime_lem_58 p.1.P S
  have key : (h.artinGaloisDef_1204 p).tau_2 t S = (h.artinGaloisDef_276 p).val_fld_6550.T'.rel (h.artinGaloisDef_266 p (h.artinGaloisDef_276 p).val_fld_6550 (S.map (toF t)))
      ((h.artinGaloisDef_276 p).val_fld_6550.iso κ' ((((h.artinGaloisDef_276 p).val_fld_6550.iso κ).symm (h.artinGaloisDef_266 p (h.artinGaloisDef_276 p).val_fld_6550 S)).map t)) := rfl
  rw [key, ← (h.artinGaloisDef_276 p).val_fld_6550.prop_fld_1316, (h.artinGaloisDef_276 p).val_fld_6550.matrix_fld_8,
    h.artin_galois_eq_of_ideal_prime_lem_8 p (h.artinGaloisDef_276 p).val_fld_6550 (h.artinGaloisDef_276 p).ε (h.artinGaloisDef_276 p).hε (h.artinGaloisDef_276 p).prop_fld_734 (h.artinGaloisDef_276 p).hε0
      (h.artinGaloisDef_276 p).hu (h.artinGaloisDef_276 p).hu' (h.artinGaloisDef_276 p).hcard,
    h.artin_galois_eq_of_ideal_prime_lem_8 p (h.artinGaloisDef_276 p).val_fld_6550 (h.artinGaloisDef_276 p).ε (h.artinGaloisDef_276 p).hε (h.artinGaloisDef_276 p).prop_fld_734 (h.artinGaloisDef_276 p).hε0
      (h.artinGaloisDef_276 p).hu (h.artinGaloisDef_276 p).hu' (h.artinGaloisDef_276 p).hcard,
    witt_subspace_eq_of_matrix_prime_lem _ _ hT (h.artinGaloisDef_276 p).hε (h.artinGaloisDef_276 p).hu (h.artinGaloisDef_276 p).hu' t _ hB.1 hBs hB.2.1]

open Classical in
def primeIdealPrimeDef (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) : ℕ → 𝓞 L :=
  if h_step_hyp_63464 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_step_hyp_63464.1
    (h.polynomial_rings_eq_lem_5766 hP 𝔓 h_step_hyp_63464.2).ε
  else fun _ => 0

open Classical in
def IdealPrimeStruct34 (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) :
    ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D) :=
  if h_step_hyp_63464 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 then
    haveI := h_step_hyp_63464.1
    (h.polynomial_rings_eq_lem_5766 hP 𝔓 h_step_hyp_63464.2).u
  else fun (κ : Type) [Fintype κ] => (h.A.pl P).T.o.pow (κ × h.D)

theorem ideal_prime_ne_lem_8 (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L))
    (h_step_hyp_63464 : 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓) :
    IsIdealMemPred8 P (h.primeIdealPrimeDef P hP 𝔓) ∧ (∀ N : ℕ, h.primeIdealPrimeDef P hP 𝔓 N - 1 ∈ 𝔓 ^ N) ∧
      (∀ (N : ℕ) (𝔔 : Ideal (𝓞 L)), 𝔔.IsPrime → ((P : ℕ) : 𝓞 L) ∈ 𝔔 → 𝔔 ≠ 𝔓 →
        h.primeIdealPrimeDef P hP 𝔓 N ∈ 𝔔 ^ N) ∧
      CoreArithmeticStruct310 (h.A.pl P).T h.ω (h.primeIdealPrimeDef P hP 𝔓) (h.IdealPrimeStruct34 P hP 𝔓) := by
  haveI := h_step_hyp_63464.1
  unfold primeIdealPrimeDef IdealPrimeStruct34
  rw [dif_pos h_step_hyp_63464, dif_pos h_step_hyp_63464]
  exact ⟨(h.polynomial_rings_eq_lem_5766 hP 𝔓 h_step_hyp_63464.2).hε, (h.polynomial_rings_eq_lem_5766 hP 𝔓 h_step_hyp_63464.2).prop_fld_734, (h.polynomial_rings_eq_lem_5766 hP 𝔓 h_step_hyp_63464.2).hε0,
    (h.polynomial_rings_eq_lem_5766 hP 𝔓 h_step_hyp_63464.2).hu⟩

theorem artin_galois_eq_of_ideal_matrix_lem (P : Nat.Primes) (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) (p : CoreArithmeticNs226 L) (hp : p.1.P = P)
    (hk : p.1.prime_eventually_lem = 𝔓) {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) * (h.artinGaloisDef_1204 p).tau_2 t S =
      (h.A.pl P).T.rel (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t))) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')
        (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ') := by
  rcases p with ⟨⟨P', ι⟩, hg⟩
  change P' = P at hp
  subst hp
  change RingHom.ker ι = 𝔓 at hk
  subst hk
  refine (h.artin_galois_eq_of_matrix_lem_64 ⟨⟨P', ι⟩, hg⟩ t S).trans ?_
  have h_step_hyp_63464 : (RingHom.ker ι).IsPrime ∧ ((P' : ℕ) : 𝓞 L) ∈ RingHom.ker ι :=
    ⟨RingHom.ker_isPrime ι, prime_mem_lem_20 ι⟩
  unfold IdealPrimeStruct34
  rw [dif_pos h_step_hyp_63464]
  rfl

theorem sum_le_of_matrix_prime_lem (P : Nat.Primes) (s : Finset (CoreArithmeticNs226 L)) (hs : ∀ p ∈ s, p.1.P = P) {κ κ' : Type}
    [Fintype κ] [Fintype κ'] (t : Matrix κ' κ (𝓞 L)) (S : h.W.M.Sub κ) :
    ∑ p ∈ s, (h.artinGaloisDef_1204 p).tau_2 t S ≤ h.A.matrixMatrixPrimeDef P (matrixDef_8 h.ω t) (h.e κ S) := by
  classical
  rcases s.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp
  have hP : CoreArithmeticNs3170 L P := hs p₀ hp₀ ▸ p₀.2
  have hT : (h.A.pl P).T.MatrixLinearNs P := h.matrix_eq_of_prime_lem_10 P
  have hB := (h.A.prop_fld_224 P (h.e κ S)).1
  have hBs := h.artin_galois_prop_of_prime_lem_58 P S
  have hX := (h.A.prop_fld_224 P (h.e κ' (S.map (toF t)))).1
  have hXs := h.artin_galois_prop_of_prime_lem_58 P (S.map (toF t))
  have hY : matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ∈ (h.A.pl P).T.C (κ' × h.D) :=
    (h.A.pl P).T.matrix_mem_fld_2 _ _ hB.1
  have h_step_hyp_32108 := artin_galois_prop_of_matrix_lem_4 t hBs
  have h_step_hyp_23804 : matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ≤ (h.A.pl P).T.o.pow (κ' × h.D) :=
    (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ hB.2.1).trans (artin_galois_le_of_matrix_lem _)
  have key : h.A.matrixMatrixPrimeDef P (matrixDef_8 h.ω t) (h.e κ S) = (h.A.pl P).T.rel
      (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t)))) (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S))) := by
    unfold MatrixLinearNs110.matrixMatrixPrimeDef matrixMatrixDef_244
    rw [h.artin_galois_eq_of_matrix_lem_72]
  rw [key]
  have hs' : ∀ 𝔓 ∈ s.image (fun p : CoreArithmeticNs226 L => p.1.prime_eventually_lem), 𝔓.IsPrime ∧ ((P : ℕ) : 𝓞 L) ∈ 𝔓 := by
    intro 𝔓 h_step_hyp_63464
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 h_step_hyp_63464
    exact ⟨ideal_prime_mem_lem_6 p, matrix_mem_of_prime_lem P p (hs p hp)⟩
  calc ∑ p ∈ s, (h.artinGaloisDef_1204 p).tau_2 t S
      = ∑ 𝔓 ∈ s.image (fun p : CoreArithmeticNs226 L => p.1.prime_eventually_lem), ∑ p ∈ s with p.1.prime_eventually_lem = 𝔓, (h.artinGaloisDef_1204 p).tau_2 t S :=
        (Finset.sum_fiberwise_of_maps_to (g := fun p : CoreArithmeticNs226 L => p.1.prime_eventually_lem)
          (by intro p hp; exact Finset.mem_image_of_mem _ hp) _).symm
    _ ≤ ∑ 𝔓 ∈ s.image (fun p : CoreArithmeticNs226 L => p.1.prime_eventually_lem),
          (h.A.pl P).T.rel (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t))) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')
            (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ') := by
        refine Finset.sum_le_sum fun 𝔓 h_step_hyp_63464 => ?_
        haveI := (hs' 𝔓 h_step_hyp_63464).1
        have core_arithmetic_eq_zero_lem_46 : 0 < idealNormIdealIdealDef L P 𝔓 := (card_lt_of_ideal_prime_lem 𝔓 (hs' 𝔓 h_step_hyp_63464).2).1
        have hF : ∀ p ∈ s.filter (fun p : CoreArithmeticNs226 L => p.1.prime_eventually_lem = 𝔓),
            (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) * (h.artinGaloisDef_1204 p).tau_2 t S =
              (h.A.pl P).T.rel (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t))) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')
                (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ') := by
          intro p hp
          rw [Finset.mem_filter] at hp
          exact h.artin_galois_eq_of_ideal_matrix_lem P hP 𝔓 p (hs p hp.1) hp.2 t S
        have hcard := card_le_of_ideal_prime_lem P s hs 𝔓
        have h0 : (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) ≠ 0 := by exact_mod_cast core_arithmetic_eq_zero_lem_46.ne'
        have htop : (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
        have hmul : (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.prime_eventually_lem = 𝔓, (h.artinGaloisDef_1204 p).tau_2 t S ≤
            (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t))) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')
              (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ') := by
          rw [Finset.mul_sum, Finset.sum_congr rfl hF, Finset.sum_const, nsmul_eq_mul]
          gcongr
        calc ∑ p ∈ s with p.1.prime_eventually_lem = 𝔓, (h.artinGaloisDef_1204 p).tau_2 t S
            = (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞)⁻¹ * ((idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) * ∑ p ∈ s with p.1.prime_eventually_lem = 𝔓, (h.artinGaloisDef_1204 p).tau_2 t S) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
          _ ≤ (idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞)⁻¹ * ((idealNormIdealIdealDef L P 𝔓 : ℝ≥0∞) * (h.A.pl P).T.rel (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t))) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')
                (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')) := by gcongr
          _ = (h.A.pl P).T.rel (h.A.IsPolynomialRingsExistsPred102 P (h.e κ' (S.map (toF t))) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ')
                (matrixMatrixDef_244 (h.A.pl P).T h.ω t (h.A.IsPolynomialRingsExistsPred102 P (h.e κ S)) ⊓ h.IdealPrimeStruct34 P hP 𝔓 κ') := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel h0 htop, one_mul]
    _ ≤ _ :=
        core_arithmetic_prop_of_ideal_prime_lem _ _ hT (fun N a ha => ideal_mem_of_prime_lem_8 hP N a ha) _ hs' (h.primeIdealPrimeDef P hP)
          (fun 𝔓 h_step_hyp_63464 => (h.ideal_prime_ne_lem_8 P hP 𝔓 (hs' 𝔓 h_step_hyp_63464)).1)
          (fun 𝔓 h_step_hyp_63464 => (h.ideal_prime_ne_lem_8 P hP 𝔓 (hs' 𝔓 h_step_hyp_63464)).2.1)
          (fun 𝔓 h_step_hyp_63464 => (h.ideal_prime_ne_lem_8 P hP 𝔓 (hs' 𝔓 h_step_hyp_63464)).2.2.1) (h.IdealPrimeStruct34 P hP)
          (fun 𝔓 h_step_hyp_63464 => (h.ideal_prime_ne_lem_8 P hP 𝔓 (hs' 𝔓 h_step_hyp_63464)).2.2.2) _ _ hX.1 hXs hX.2.1 hY h_step_hyp_32108 h_step_hyp_23804

end Ext

end AnalyticZeroFree.Field

