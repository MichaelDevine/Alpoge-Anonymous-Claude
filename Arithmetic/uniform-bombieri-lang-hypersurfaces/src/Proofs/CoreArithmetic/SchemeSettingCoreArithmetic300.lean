module

public import Proofs.SchemesCurves.SchemeSettingBombieriLang

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem core_arithmetic_prop_lem_300 {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriForm k K n m}
    (hω : IsRegularOn k n m S ω) : IsRegularOn k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private theorem core_arithmetic_exists_lem_316 (Y : ArtinGaloisNs80 k K) (O : ValuationSubring K) :
    ∃ b, ∀ i, Y.x i / Y.x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  refine ⟨b, fun i => ?_⟩
  have hpos : 0 < O.valuation (Y.x b) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Y.x_ne b))
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb i (Finset.mem_univ i)

private theorem artin_galois_mem_of_prime_lem_60 (Y : ArtinGaloisNs80 k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (b : Fin (Y.M + 1)) (hb : ∀ i, Y.x i / Y.x b ∈ O) :
    ∀ y ∈ Y.artin_galois_eq_lem_7100 b, y ∈ O := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hb i
  | algebraMap a => exact hk a
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

private theorem prime_subset_lem (Y : ArtinGaloisNs80 k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) :
    ∃ b, ∃ q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b), Y.localRing b q ⊆ O := by
  obtain ⟨b, hb⟩ := core_arithmetic_exists_lem_316 Y O
  have hc := artin_galois_mem_of_prime_lem_60 Y O hk b hb
  let φ : Y.artin_galois_eq_lem_7100 b →+* O :=
    { toFun := fun s => ⟨s, hc s s.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨b, ⟨(IsLocalRing.maximalIdeal O).comap φ, Ideal.IsPrime.comap φ⟩, ?_⟩
  rintro y ⟨s, hs, hsy⟩
  have hu : IsUnit (φ s) := by
    by_contra h
    exact hs (Ideal.mem_comap.2 ((IsLocalRing.mem_maximalIdeal _).2 (mem_nonunits_iff.2 h)))
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.1 hu
  have h_step_hyp_14074 : (s : K) * (w : K) = 1 := congrArg Subtype.val hw
  have hy : y = (s : K) * y * (w : K) := by
    rw [mul_comm (s : K) y, mul_assoc, h_step_hyp_14074, mul_one]
  rw [hy]
  exact O.mul_mem _ _ (hc _ hsy) w.2

theorem core_arithmetic_eq_lem_8498 : SchemesCurvesStruct30 := by
  intro k K _ _ _ n Y ⟨matrix_linear_mem_lem_1702, m, ω, hind, hreg⟩
  refine ⟨matrix_linear_mem_lem_1702, m, ω, hind, fun i O hO => ?_⟩
  obtain ⟨b, q, hsub⟩ := prime_subset_lem Y O hO.1
  exact core_arithmetic_prop_lem_300 hsub (hreg i b q)

end Arithmetic2.V.SchemeSetting
