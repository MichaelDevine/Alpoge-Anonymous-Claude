module

public import Proofs.NumberField.NumberFieldDerivationKaehler

@[expose] public section

namespace aux_sym_5167.V.aux_sym_956

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private theorem aux_lem_2167 {n m : ℕ} {S T : Set K} (h : S ⊆ T) {ω : PluriFormInternal k K n m}
    (hω : auxDef_11757 k n m S ω) : auxDef_11757 k n m T ω := by
  obtain ⟨t, c, z, hc, hz, rfl⟩ := hω
  exact ⟨t, c, z, fun a => h (hc a), fun a e i => h (hz a e i), rfl⟩

private theorem aux_mem_lem_584 (Y : AuxNs400 k K) (O : ValuationSubring K) :
    ∃ b, ∀ i, Y.x i / Y.x b ∈ O := by
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  refine ⟨b, fun i => ?_⟩
  have hpos : 0 < O.valuation (Y.x b) :=
    zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 (Y.x_ne b))
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb i (Finset.mem_univ i)

private theorem aux_mem_lem_2069 (Y : AuxNs400 k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) (b : Fin (Y.M + 1)) (hb : ∀ i, Y.x i / Y.x b ∈ O) :
    ∀ y ∈ Y.aux_sym_7565 b, y ∈ O := by
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    exact hb i
  | algebraMap a => exact hk a
  | add x y _ _ hx hy => exact O.add_mem _ _ hx hy
  | mul x y _ _ hx hy => exact O.mul_mem _ _ hx hy

private theorem subset_of_alg_hom_lem (Y : AuxNs400 k K) (O : ValuationSubring K)
    (hk : ∀ a : k, algebraMap k K a ∈ O) :
    ∃ b, ∃ q : PrimeSpectrum (Y.aux_sym_7565 b), Y.aux_sym_5398 b q ⊆ O := by
  obtain ⟨b, hb⟩ := aux_mem_lem_584 Y O
  have hc := aux_mem_lem_2069 Y O hk b hb
  let φ : Y.aux_sym_7565 b →+* O :=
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
  have h_step_12413 : (s : K) * (w : K) = 1 := congrArg Subtype.val hw
  have hy : y = (s : K) * y * (w : K) := by
    rw [mul_comm (s : K) y, mul_assoc, h_step_12413, mul_one]
  rw [hy]
  exact O.mul_mem _ _ (hc _ hsy) w.2

theorem aux_lem_10994 : auxDef_1583 := by
  intro k K _ _ _ n Y ⟨aux_sym_6778, m, ω, hind, hreg⟩
  refine ⟨aux_sym_6778, m, ω, hind, fun i O hO => ?_⟩
  obtain ⟨b, q, hsub⟩ := subset_of_alg_hom_lem Y O hO.1
  exact aux_lem_2167 hsub (hreg i b q)

end aux_sym_5167.V.aux_sym_956
