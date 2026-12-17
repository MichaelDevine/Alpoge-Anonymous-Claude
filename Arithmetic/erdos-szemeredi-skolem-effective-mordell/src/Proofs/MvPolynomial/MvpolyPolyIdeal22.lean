module
public import Proofs.Valuation.ValuationMvpolyPolyNeZero

@[expose] public section

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Fintype AuxNs6076

public theorem aux_lem_4049 : AuxNs6076 := by
  intro hIJ aux_sym_5952 hR ι α β γ K _ _ _ _ s ρ b n w θ u v π p _ hp ha c hc S _ _ O t y f hf i j a
  obtain ⟨hinj, hfp, h_step_43487, aux_sym_1515, hF⟩ := hf
  haveI : CharP S p := charP_of_injective_algebraMap (algebraMap (aux_sym_4249.aux_sym_1256.aux_sym_7932 p) S).injective p
  have h_step_20985 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      aeval (R := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) t (map (Int.castRingHom _) g) = aeval t g := fun g => by
    rw [← algebraMap_int_eq, MvPolynomial.aeval_map_algebraMap]
  have h_step_12688 : (map (Int.castRingHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) π.Δ).coeff (Finsupp.single 0 π.Δ.totalDegree) ≠ 0 :=
    coeff_ne_zero_of_mvpoly_lem p π.size.2.2.1 hp π.ne_zero.2.2.1
  have h_step_4454 : map (Int.castRingHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p)) π.Δ ≠ 0 := fun h => h_step_12688 (by rw [h]; simp)
  have h_step_40335 : aeval t π.Δ ≠ 0 := by
    rw [← h_step_20985]
    exact (map_ne_zero_iff _ hinj).2 h_step_4454
  have h_step_25625 := π.homogeneous.1.map (Int.castRingHom (aux_sym_4249.aux_sym_1256.aux_sym_7932 p))
  have aux_sym_8921 := h_step_25625.totalDegree h_step_4454
  have hres : ∀ g : MvPolynomial (Fin (n + 1)) (aux_sym_4249.aux_sym_1256.aux_sym_7932 p), g ≠ 0 → ¬ f ∣ rename Fin.succ g :=
    fun g hg => hR _ (n + 1) _ f g (by rw [aux_sym_8921]; exact h_step_25625) (by rw [aux_sym_8921]; exact h_step_12688) hg hfp h_step_43487
  have h_step_24841 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval t g ∈ O := fun g => by
    rw [← h_step_20985]; exact (aux_sym_1515 _).1
  have hsep : ∃ (p₁ p₂ : Polynomial (MvPolynomial (Fin (n + 2)) ℤ)) (e : ℕ), Polynomial.derivative π.F * p₁ + π.F * p₂ = Polynomial.C π.Δ ^ e := by
    obtain ⟨a₁, a₂, h⟩ := Ideal.mem_span_pair.mp π.separable
    exact ⟨a₂, a₁, 1, by rw [pow_one, ← h]; ring⟩
  let aux_sym_2723 : StandardEtalePair (MvPolynomial (Fin (n + 2)) ℤ) := ⟨π.F, π.monic.1, Polynomial.C π.Δ, hsep⟩
  letI : Algebra (MvPolynomial (Fin (n + 2)) ℤ) S := (aeval (R := ℤ) t).toRingHom.toAlgebra
  have aux_sym_5060 : aux_sym_2723.HasMap y := ⟨by rw [Polynomial.aeval_def]; exact hF, by
    rw [Polynomial.aeval_C]; exact h_step_40335.isUnit⟩
  let ev : aux_sym_2723.Ring →+* S := (aux_sym_2723.lift y aux_sym_5060).toRingHom
  have h_step_17278 : ∀ g, ev (algebraMap _ aux_sym_2723.Ring g) = aeval t g := fun g => (aux_sym_2723.lift y aux_sym_5060).commutes g
  have h_step_6051 : ev aux_sym_2723.X = y := aux_sym_2723.lift_X y aux_sym_5060
  set aux_sym_826 : Fin (n + 2) → aux_sym_2723.Ring := fun j => algebraMap (MvPolynomial (Fin (n + 2)) ℤ) aux_sym_2723.Ring (X j) with h_step_6472
  have h_step_36370 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ, aeval aux_sym_826 g = algebraMap _ aux_sym_2723.Ring g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => first | simp | rw [aeval_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hf, aux_sym_826]
  have h_step_24037 : (aeval aux_sym_826).toRingHom = algebraMap _ aux_sym_2723.Ring := RingHom.ext h_step_36370
  have h_step_44809 : IsUnit (aeval aux_sym_826 π.Δ) := by
    rw [h_step_36370]
    have h2 : IsUnit (Polynomial.aeval aux_sym_2723.X (Polynomial.C π.Δ)) := StandardEtalePair.hasMap_X.2
    rwa [Polynomial.aeval_C] at h2
  have hFH : π.F.eval₂ (aeval aux_sym_826).toRingHom aux_sym_2723.X = 0 := by
    rw [h_step_24037, ← Polynomial.aeval_def]
    exact (StandardEtalePair.hasMap_X (P := aux_sym_2723)).1
  obtain ⟨i₀, j₀, aux_sym_2202⟩ := π.point
  have hP := aux_sym_2202 aux_sym_2723.Ring aux_sym_826 aux_sym_2723.X h_step_44809.unit h_step_44809.unit_spec.symm hFH
  set xH : Option ι → aux_sym_2723.Ring := fun o => h_step_44809.unit⁻¹.1 * (π.num o).eval₂ (aeval aux_sym_826).toRingHom aux_sym_2723.X with hxH
  set aux_sym_1027 : Fin π.N → aux_sym_2723.Ring := fun k => h_step_44809.unit⁻¹.1 * (π.aux_sym_1281 k).eval₂ (aeval aux_sym_826).toRingHom aux_sym_2723.X with h_step_44395
  have h_step_38494 : AuxNs3351 w (xH ∘ some) := hP.1
  have h_step_9845 : ∀ j, aux_sym_826 j = ∑ q, (π.ℓ j q : aux_sym_2723.Ring) * aux_sym_3969 ρ θ u xH q := hP.2.2.1
  have h_step_31373 : aux_sym_1027 ∘ π.base = aux_sym_826 := hP.2.2.2.1
  have h_step_55206 : ∀ q, aux_sym_1027 (π.product q) = π.lead * aux_sym_3969 ρ θ u xH q := hP.2.2.2.2.1
  have h_step_10862 : ∀ i, aeval aux_sym_1027 (π.rel i) = 0 := hP.2.2.2.2.2.1
  have h_step_53781 : ∀ k, (π.eqn k).eval₂ (aeval aux_sym_826).toRingHom (aux_sym_1027 k) = 0 := hP.2.2.2.2.2.2
  have h_step_34796 : ev.comp (aeval aux_sym_826).toRingHom = (aeval (R := ℤ) t).toRingHom := by
    rw [h_step_24037]; exact RingHom.ext h_step_17278
  have h_step_35278 : ev (h_step_44809.unit⁻¹.1) = (aeval t π.Δ)⁻¹ := by
    rw [map_units_inv, IsUnit.unit_spec]
    exact congrArg _ (RingHom.congr_fun h_step_34796 π.Δ)
  have h_step_36924 : ∀ P : Polynomial (MvPolynomial (Fin (n + 2)) ℤ),
      ev (P.eval₂ (aeval aux_sym_826).toRingHom aux_sym_2723.X) = P.eval₂ (aeval (R := ℤ) t).toRingHom y := fun P => by
    rw [Polynomial.hom_eval₂, h_step_34796, h_step_6051]
  have hL : ∀ o, ev (xH o) = aux_sym_2772 π t y o := fun o => by
    simp only [xH, aux_sym_2772, map_mul, h_step_35278, h_step_36924]
  have h_step_1814 : ∀ j, ev (aux_sym_826 j) = t j := fun j => by
    show ev (algebraMap (MvPolynomial (Fin (n + 2)) ℤ) aux_sym_2723.Ring (X j)) = t j
    rw [h_step_17278, aeval_X]
  have h_step_19280 : ∀ j, ev (aux_sym_1027 (π.base j)) = t j := fun j => by
    rw [show aux_sym_1027 (π.base j) = aux_sym_826 j from congrFun h_step_31373 j, h_step_1814]
  have h_step_18363 : AuxNs3351 w (aux_sym_2772 π t y ∘ some) := fun g hg => by
    have := congrArg ev (h_step_38494 g hg)
    rw [aeval_of_mvpoly_lem_11, map_zero] at this
    simpa [Function.comp_def, hL] using this
  have hint : ∀ k, ev (aux_sym_1027 k) ∈ O := fun k => by
    refine mem_of_poly_coeff_lem_11 O ((π.monic.2 k).map (aeval (R := ℤ) t).toRingHom) (fun l => ?_) (r := ev (aux_sym_1027 k)) ?_
    · rw [Polynomial.coeff_map]; exact h_step_24841 _
    · rw [Polynomial.eval_map, ← h_step_34796, ← Polynomial.hom_eval₂, h_step_53781, map_zero]
  set aux_sym_7654 : Fin π.N → O := fun k => ⟨ev (aux_sym_1027 k), hint k⟩ with h_step_3755
  have h_step_27609 : ∀ g : MvPolynomial (Fin π.N) ℤ, ((aeval aux_sym_7654 g : O) : S) = ev (aeval aux_sym_1027 g) := fun g => by
    show algebraMap O S _ = _
    rw [aeval_of_mvpoly_lem_11, aeval_of_mvpoly_lem_11]
    rfl
  have h_step_7072 : ∀ g : MvPolynomial (Fin (n + 2)) ℤ,
      ((aeval (fun j => aux_sym_7654 (π.base j)) g : O) : S) = aeval t g := fun g => by
    show algebraMap O S _ = _
    rw [aeval_of_mvpoly_lem_11]
    exact congrArg (fun x => aeval x g) (funext h_step_19280)
  have aux_sym_4595 := π.smooth (IsLocalRing.ResidueField O) (fun k => IsLocalRing.residue O (aux_sym_7654 k))
    (fun i => by
      rw [← aeval_of_mvpoly_lem_11, IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_step_27609, h_step_10862, map_zero,
        map_zero]
      exact zero_lt_one)
    (by
      rw [show ((fun k => IsLocalRing.residue O (aux_sym_7654 k)) ∘ π.base) =
          (fun j => IsLocalRing.residue O (aux_sym_7654 (π.base j))) from rfl, ← aeval_of_mvpoly_lem_11,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_step_7072, ← h_step_20985]
      exact ((aux_sym_1515 _).2).2 h_step_43487)
    (by
      intro h0
      rw [show ((fun k => IsLocalRing.residue O (aux_sym_7654 k)) ∘ π.base ∘ Fin.succ) =
          (fun j => IsLocalRing.residue O (aux_sym_7654 (π.base j))) ∘ Fin.succ from rfl, ← aeval_rename, ← aeval_of_mvpoly_lem_11,
        IsLocalRing.residue_eq_zero_iff, O.valuation_lt_one_iff, h_step_7072, ← h_step_20985, map_rename] at h0
      exact hres _ (ne_zero_of_mvpoly_lem p π.size.2.2.2.2.2.1 hp π.ne_zero.2.2.2.1) (((aux_sym_1515 _).2).1 h0))
  have h_step_19501 : mvpolyMatrixDetDef_4 (card (Fin (n + 2))) π.rel (ev ∘ aux_sym_1027) (O.valuation · = 1) := by
    rw [Fintype.card_fin]
    exact eq_of_mvpoly_local_ring_lem O (n + 2) π.rel aux_sym_7654 aux_sym_4595
  have h_step_34666 : ∀ ξ : Fin (n + 2) → S, ∃ δ, AuxNs60.AuxNs1965 p ev 1 δ ∧ ∀ j, δ (aux_sym_1027 (π.base j)) = ξ j := fun ξ => by
    obtain ⟨δ, hδ, h_step_11440⟩ := aux_sym_5952 p (Fin (n + 2)) S aux_sym_2723 ev ξ
    exact ⟨δ, hδ, fun j => by rw [show aux_sym_1027 (π.base j) = aux_sym_826 j from congrFun h_step_31373 j]; exact h_step_11440 j⟩
  obtain ⟨h_step_34387, h_step_15194, h_step_1962⟩ := hIJ p aux_sym_2723.Ring S (Fin π.N) ℕ (Fin (n + 2)) O ev aux_sym_1027 π.base π.rel h_step_10862 hint h_step_19501 h_step_34666
  set δ : MvPolynomial ι ℤ → S := fun g => h_step_34387 (aeval (xH ∘ some) g) with h_step_52427
  have h_step_24592 : ev.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom = (aeval (R := ℤ) (aux_sym_2772 π t y ∘ some)).toRingHom :=
    RingHom.ext fun g => by
      show ev (aeval (xH ∘ some) g) = aeval (aux_sym_2772 π t y ∘ some) g
      rw [aeval_of_mvpoly_lem_11]
      simp [Function.comp_def, hL]
  have h_step_44454 : mvpolyIdealAlgHomDef_11 p (AuxNs2876.aux_decl_31 w) (aux_sym_2772 π t y ∘ some) δ := by
    refine ⟨?_, fun G hG => ?_⟩
    · have := h_step_15194.comp (aeval (R := ℤ) (xH ∘ some)).toRingHom
      rwa [h_step_24592] at this
    · have hG' : aeval w G = 0 := by simpa [AuxNs2876.aux_decl_31] using hG
      show h_step_34387 (aeval (xH ∘ some) G) = 0
      rw [h_step_38494 G hG', h_step_15194.aux_eq_zero_lem_15]
  set aux_sym_8567 : β × α × α → S := aux_sym_3969 ρ θ u (aux_sym_2772 π t y) with h_step_50021
  have h_step_53414 : ∀ q, ev (aux_sym_3969 ρ θ u xH q) = aux_sym_8567 q := fun q => by
    simp only [aux_sym_3969, aux_sym_8567, map_mul, map_pow, hL]
  have h_step_41003 : (π.lead : S) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff S p]
    intro hd
    have h1 : π.lead ≤ s := by have := π.size.1; omega
    have h2 : s < 2 ^ s := Nat.lt_two_pow_self
    exact absurd (Nat.le_of_dvd π.ne_zero.2.1 hd) (by omega)
  have h_step_16278 : ∀ q, aux_sym_8567 q ∈ O := fun q => by
    have h := hint (π.product q)
    rw [h_step_55206, map_mul, map_natCast, h_step_53414] at h
    rw [← inv_mul_cancel_left₀ h_step_41003 (aux_sym_8567 q)]
    exact mul_mem (mem_of_prime_lem_82 p O _) h
  have h_step_34371 : ∀ q, h_step_34387 (aux_sym_3969 ρ θ u xH q) ∈ O := fun q => by
    refine mem_of_ring_hom_prime_lem_2 p O h_step_15194 π.lead _ h_step_41003 (by rw [h_step_53414]; exact h_step_16278 q) ?_
    rw [← h_step_55206]
    exact h_step_1962 _
  have htS : ∀ j, t j = ∑ q, (π.ℓ j q : S) * aux_sym_8567 q := fun j => by
    rw [← h_step_1814, h_step_9845 j, map_sum]
    simp only [map_mul, map_intCast, h_step_53414]
  have aux_sym_799 : ¬ O.valuation (t 1) < 1 := by
    intro h
    rw [← aeval_X (R := aux_sym_4249.aux_sym_1256.aux_sym_7932 p) t 1] at h
    refine hres (X 0) (X_ne_zero _) ?_
    rw [rename_X, Fin.succ_zero_eq_one]
    exact ((aux_sym_1515 _).2).1 h
  obtain ⟨qs, hqs⟩ := eq_of_sum_lem_7 O aux_sym_8567 (π.ℓ 1) h_step_16278 (by rw [← htS]; exact aux_sym_799)
  obtain ⟨a₀, ha₀⟩ := ha
  have hθ₀ : aux_sym_2772 π t y (some (θ a₀)) = 1 := by
    have h := h_step_18363 (X (θ a₀) - 1) (by simp [ha₀])
    simpa [sub_eq_zero] using h
  haveI : Nonempty α := ⟨a₀⟩
  obtain ⟨a', ha'⟩ := Finite.exists_max fun a => O.valuation (aux_sym_2772 π t y (some (θ a)))
  have h1 : 1 ≤ O.valuation (aux_sym_2772 π t y (some (θ a'))) := by
    simpa [hθ₀] using ha' a₀
  have hM : O.valuation (aux_sym_8567 (qs.1, a', a')) = 1 := by
    refine le_antisymm ((O.valuation_le_one_iff _).2 (h_step_16278 _)) ?_
    rw [← hqs]
    simp only [aux_sym_8567, aux_sym_3969, map_mul, map_pow]
    exact mul_le_mul' (mul_le_mul_right (pow_le_pow_left' (ha' _) ρ) _) (ha' _)
  have h_step_41586 : aux_sym_2772 π t y (some (θ a')) ≠ 0 := fun h0 => by
    rw [h0, map_zero] at h1
    exact not_le.mpr zero_lt_one h1
  have h_step_31837 : auxDef_11997 p O (aux_sym_2772 π t y ∘ some ∘ θ) (fun b => δ (X (θ b))) a' := by
    refine ⟨h_step_41586, fun b' => ⟨?_, ?_⟩⟩
    · simp only [Function.comp_apply]
      rw [← O.valuation_le_one_iff, map_div₀]
      exact (div_le_one₀ (zero_lt_iff.2 (by rwa [Ne, map_eq_zero]))).2 (ha' b')
    · simp only [δ, aeval_X, Function.comp_apply]
      set aux_sym_9827 := xH none * xH (some (u qs.1)) * xH (some (θ a')) ^ ρ with h_step_39551
      have h_step_19072 : ∀ b'', aux_sym_3969 ρ θ u xH (qs.1, a', b'') = aux_sym_9827 * xH (some (θ b'')) := fun _ => rfl
      have hE : ∀ b'', ev aux_sym_9827 ^ p * h_step_34387 (xH (some (θ b''))) + aux_sym_2772 π t y (some (θ b'')) ^ p * h_step_34387 aux_sym_9827 ∈ O :=
        fun b'' => by
          rw [← hL, ← h_step_15194.map_mul, ← h_step_19072]
          exact h_step_34371 _
      have h_step_12850 : ∀ b'', ev aux_sym_9827 * aux_sym_2772 π t y (some (θ b'')) = aux_sym_8567 (qs.1, a', b'') := fun b'' => by
        rw [← hL, ← map_mul, ← h_step_19072, h_step_53414]
      exact aux_sym_2929 O p (by rw [h_step_12850]; exact hM) (hE a') (hE b') (by rw [h_step_12850]; exact h_step_16278 _)
  obtain ⟨i', hi'⟩ := hc S O (aux_sym_2772 π t y ∘ some) δ a' h_step_18363 h_step_44454 h_step_31837 j
  exact aux_mem_lem_2462 O p ρ b hi' (ha' a) h1 (h_step_16278 (i', a', a')) (h_step_16278 (i, a', a'))

end aux_sym_5167.aux_sym_6953.AuxNs6656.AuxNs4388
