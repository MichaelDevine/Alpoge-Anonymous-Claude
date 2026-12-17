module
public import Proofs.MvPolynomial.MvpolyMatrixDet86

@[expose] public section

namespace aux_sym_5167.aux_sym_6953.AuxNs60

variable {p g n n' : ℕ} {ι B S R K J L σ A : Type} [CommRing B] [CommRing S] [CommRing R]
  [CommRing K] [Algebra B S] [Algebra R K] [CommRing A] {𝒟 : aux_sym_2482 g n n' ι B S R K}

namespace aux_sym_2482.aux_sym_5061

variable (μ : 𝒟.aux_sym_5061 J L) (y : R →+* A)

private theorem aux_eq_lem_6341 (ω ω' : 𝒟.aux_sym_4531) :
    μ.aux_sym_77 y (ω + ω') = μ.aux_sym_77 y ω + μ.aux_sym_77 y ω' := by
  ext l; simp [aux_sym_77]

private theorem aux_eq_lem_11612 (t : R) (ω : 𝒟.aux_sym_4531) : μ.aux_sym_77 y (t • ω) = y t • μ.aux_sym_77 y ω := by
  ext l; simp [aux_sym_77]

private theorem sum_eq_of_finset_lem_64 {κ : Type} (s : Finset κ) (ω : κ → 𝒟.aux_sym_4531) :
    μ.aux_sym_77 y (∑ i ∈ s, ω i) = ∑ i ∈ s, μ.aux_sym_77 y (ω i) := by
  ext l; simp [aux_sym_77]

end aux_sym_2482.aux_sym_5061

private theorem sum_exists_of_prime_lem [Fact p.Prime] [CharP R p] [CharP K p] [Fintype σ]
    [DecidableEq σ] (h_step_41361 : ringHomPrimeSumDef) (hT : auxDef_181) {f' : σ → B} {W' : B}
    (F' : AuxNs1260 ℤ f' W') {δ : B → R} {h_step_12683 : Fin g → 𝒟.aux_sym_4531} {h_step_43885 : σ → Fin g → 𝒟.aux_sym_4531}
    (hδ : AuxNs1965 p 𝒟.base 1 δ) (hF' : 𝒟.auxDef_13043 p F' δ h_step_12683 h_step_43885) {ε : R} {j : B → R}
    {h_step_25554 : Fin g → 𝒟.aux_sym_4531} (hj : AuxNs1965 p 𝒟.base ε j) (h_step_47235 : 𝒟.AuxNs664 p ε j h_step_25554) (a : Fin g) :
    ∃ z : 𝒟.aux_decl_58 n, 𝒟.base W' ^ p • h_step_25554 a =
      ε • h_step_12683 a + ∑ s, j (f' s) • h_step_43885 s a + 𝒟.linearMapDef_2 z := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  obtain ⟨-, -, -, -, h_step_31253⟩ := h_step_41361 p B R σ f' W' F' 𝒟.base δ hδ
  obtain ⟨z, hz⟩ := hT p g n n' ι B S R K B S R K (Option σ) 𝒟 𝒟 (.aux_sym_169 𝒟)
    (Option.elim · (𝒟.base W' ^ p) fun _ => 0)
    (Option.elim · (F'.ringHomSumDef_5 p 𝒟.base δ) (F'.ringHomDef_48 p 𝒟.base))
    (Option.elim · h_step_12683 h_step_43885) ε j h_step_25554 (Option.elim · ε fun s => j (f' s)) (𝒟.base W' ^ p)
    (fun i => by cases i <;> simp [hF'.1, hF'.2]) h_step_47235.aux_sym_169
    (by simp [aux_sym_2482.AuxStruct202.aux_sym_169, Fintype.sum_option, mul_comm])
    (fun b => by
      simpa [aux_sym_2482.AuxStruct202.aux_sym_169, Fintype.sum_option] using
        h_step_31253 R (.id R) ε j (by rwa [RingHom.id_comp]) b) a
  refine ⟨z, ?_⟩
  simp only [aux_sym_2482.AuxStruct202.aux_eq_lem_13195] at hz
  simpa [aux_sym_2482.AuxStruct202.aux_sym_169, Fintype.sum_option, Matrix.one_apply, ite_pow, zero_pow hp] using hz

theorem aux_lem_29091 : auxDef_8076 := by
  intro h_step_41361 hT hML hMI p _ g n n' r ι B S R K J L σ A _ _ _ _ _ _ _ _ _ _ _ 𝒟 μ f f' W W' F F' δ
    h_step_16134 h_step_12683 ϖ h_step_43885 y η β γ hr hδ hF hF' hη
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have : CharP A p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by
    rw [← map_natCast y, CharP.cast_eq_zero, map_zero])
  obtain ⟨hb, aux_sym_11019, -, -, h_step_31253⟩ := h_step_41361 p B R σ f W F 𝒟.base δ hδ
  have hd := h_step_31253 A y 1 η hη
  have hdiag (t : A) (v : Fin g → L → A) :
      μ.auxDef_11137 y β γ (fun a => t • v a) = t ^ g * μ.auxDef_11137 y β γ v := by
    simpa [Matrix.diagonal_apply, ite_smul] using
      hML g n n' r ι B S R K J L A 𝒟 μ y β γ v (Matrix.diagonal fun _ => t)
  rw [aux_sym_2482.aux_sym_5061.mvpoly_eval_of_ring_hom_lem, aux_sym_2482.aux_sym_5061.mvpoly_eval_of_ring_hom_lem, pow_mul, pow_mul, ← hdiag,
    ← hdiag]
  refine hMI g n n' r ι B S R K J L A 𝒟 μ y β γ _ _ hr fun a => ?_
  obtain ⟨z₀, hz₀⟩ := sum_exists_of_prime_lem h_step_41361 hT F' hδ hF' hb hF.1 a
  choose z hz using fun i => sum_exists_of_prime_lem h_step_41361 hT F' hδ hF' (aux_sym_11019 i) (hF.2 i) a
  have hv₀ := congrArg (μ.aux_sym_77 y) hz₀
  have aux_sym_6589 := fun i => congrArg (μ.aux_sym_77 y) (hz i)
  simp only [aux_sym_2482.aux_sym_5061.aux_eq_lem_6341, aux_sym_2482.aux_sym_5061.aux_eq_lem_11612, aux_sym_2482.aux_sym_5061.sum_eq_of_finset_lem_64,
    map_pow, zero_smul, zero_add] at hv₀ aux_sym_6589
  have hsum : y (𝒟.base W) ^ p • ∑ s, η (f' s) • μ.aux_sym_77 y (h_step_43885 s a) =
      ∑ s, y (F.ringHomSumDef_5 p 𝒟.base δ (f' s)) • μ.aux_sym_77 y (h_step_43885 s a) +
        ∑ i, η (f i) • ∑ s, y (F.ringHomDef_48 p 𝒟.base i (f' s)) • μ.aux_sym_77 y (h_step_43885 s a) := by
    simp_rw [Finset.smul_sum, smul_smul, hd, one_mul, add_smul, Finset.sum_add_distrib,
      Finset.sum_smul]
    congr 1
    exact Finset.sum_comm
  have key : y (𝒟.base W') ^ p • (μ.aux_sym_77 y (h_step_16134 a) + ∑ s, η (f s) • μ.aux_sym_77 y (ϖ s a)) -
      y (𝒟.base W) ^ p • (μ.aux_sym_77 y (h_step_12683 a) + ∑ s, η (f' s) • μ.aux_sym_77 y (h_step_43885 s a)) =
      μ.aux_sym_77 y (𝒟.linearMapDef_2 z₀) + ∑ i, η (f i) • μ.aux_sym_77 y (𝒟.linearMapDef_2 (z i)) := by
    rw [smul_add, smul_add, hsum, Finset.smul_sum, hv₀]
    simp_rw [smul_comm (y (𝒟.base W') ^ p) (η _), aux_sym_6589, smul_add, Finset.sum_add_distrib]
    abel
  rw [key]
  exact add_mem (Submodule.subset_span ⟨z₀, rfl⟩)
    (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨z i, rfl⟩))

end aux_sym_5167.aux_sym_6953.AuxNs60
