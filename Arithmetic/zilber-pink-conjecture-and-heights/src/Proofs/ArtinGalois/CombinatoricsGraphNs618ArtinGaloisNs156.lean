module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGalois266
public import Proofs.ArtinGalois.FieldIdealPrimeEq
public import Proofs.WittSubspace.CoreArithmeticNs1216MatrixEq1088Part2

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville

namespace Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

structure ArtinGaloisNs156 (P : Nat.Primes) (𝔓 : Ideal (𝓞 L)) where
  ε : ℕ → 𝓞 L
  hε : IsIdealMemPred8 P ε
  prop_fld_734 : ∀ N : ℕ, ε N - 1 ∈ 𝔓 ^ N
  hε0 : ∀ (N : ℕ) (h_ideal_hyp_140 : Ideal (𝓞 L)), h_ideal_hyp_140.IsPrime → ((P : ℕ) : 𝓞 L) ∈ h_ideal_hyp_140 → h_ideal_hyp_140 ≠ 𝔓 → ε N ∈ h_ideal_hyp_140 ^ N
  u : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  u' : ∀ (κ : Type) [Fintype κ], (h.A.pl P).T.Sub (κ × h.D)
  hu : CoreArithmeticStruct310 (h.A.pl P).T h.ω ε u
  hu' : CoreArithmeticStruct310 (h.A.pl P).T h.ω (fun N => 1 - ε N) u'
  hcard : Nat.card (𝓞 L ⧸ 𝔓) = (P : ℕ) ^ idealNormIdealIdealDef L P 𝔓
  val_fld_6550 : ArtinGaloisStableNs (h.A.pl P).T h.ω P 𝔓 u (idealNormIdealIdealDef L P 𝔓)
  a : val_fld_6550.T'.ConvexMeasureNs1594 (SchemesCurvesNs400 CombinatoricsGraphNs16)
  ha : ∀ (g : SchemesCurvesNs400 CombinatoricsGraphNs16) {κ : Type} [Fintype κ], ∀ S ∈ val_fld_6550.T'.C κ,
    val_fld_6550.J κ (a.app g S) = (h.A.polynomial_rings_eq_of_mvpoly_poly_lem_238 P).app g (val_fld_6550.J κ S)

theorem artin_galois_eq_lem_5220 {O : Type} [CommRing O] {P : ℕ} {ε : ℕ → O} (hε : IsIdealMemPred8 P ε) :
    IsIdealMemPred8 P (fun N => 1 - ε N) := by
  intro N
  refine ⟨?_, ?_⟩
  · have h1 : (1 - ε N) * (1 - ε N) - (1 - ε N) = ε N * ε N - ε N := by ring
    rw [h1]
    exact (hε N).1
  · have h2 : (1 - ε (N + 1)) - (1 - ε N) = -(ε (N + 1) - ε N) := by ring
    rw [h2]
    exact neg_mem (hε N).2

theorem ArtinGaloisNs156.schemes_curves_nonempty_of_mvpoly_poly_lem {P : Nat.Primes} (hP : CoreArithmeticNs3170 L P) (𝔓 : Ideal (𝓞 L)) [𝔓.IsPrime]
    (h_step_hyp_63464 : ((P : ℕ) : 𝓞 L) ∈ 𝔓) : Nonempty (h.ArtinGaloisNs156 P 𝔓) := by
  obtain ⟨ε, hε, prop_fld_734, hε0⟩ := ideal_prime_ne_lem_2 hP 𝔓 h_step_hyp_63464
  obtain ⟨val, zmodDef_48, mvpolyPolyMatrixDef_154⟩ := core_arithmetic_exists_lem_704 hP 𝔓 h_step_hyp_63464
  obtain ⟨hf, hcard⟩ := card_lt_of_ideal_prime_lem (L := L) 𝔓 h_step_hyp_63464
  obtain ⟨u, hu⟩ := witt_subspace_exists_of_prime_lem_2 (h.A.pl P).T h.ω (h.A.witt_subspace_eq_zero_of_prime_lem_2 P) hε
  obtain ⟨u', hu'⟩ := witt_subspace_exists_of_prime_lem_2 (h.A.pl P).T h.ω (h.A.witt_subspace_eq_zero_of_prime_lem_2 P) (artin_galois_eq_lem_5220 hε)
  obtain ⟨val_fld_6550, -⟩ := witt_subspace_prop_of_ideal_prime_lem_10 (h.A.pl P).T h.ω (h.A.witt_subspace_eq_zero_of_prime_lem_2 P) hε 𝔓 val zmodDef_48 mvpolyPolyMatrixDef_154 prop_fld_734 hε0 hu
    (idealNormIdealIdealDef L P 𝔓) hf hcard (fun p hp => PlacedTensorLiouville.CoreArithmeticNs1216.padic_val_det_eq_of_matrix_lem_2 h.A P hp)
  obtain ⟨a, ha⟩ := witt_subspace_mem_of_ideal_prime_lem_2 (h.A.witt_subspace_eq_zero_of_prime_lem_2 P) hε hu val_fld_6550 (h.A.polynomial_rings_eq_of_mvpoly_poly_lem_238 P)
  exact ⟨⟨ε, hε, prop_fld_734, hε0, u, u', hu, hu', hcard, val_fld_6550, a, ha⟩⟩

end Ext

end AnalyticZeroFree.Field
