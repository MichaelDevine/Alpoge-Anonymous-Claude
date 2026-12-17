module
public import Proofs.MvPolynomial.MvpolyLogFinsetLe3
public import Proofs.WittVector.WittNumberFieldMvpolyLe7

public section
noncomputable section
namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.AuxNs207
  AuxNs3495
open aux_sym_5167.aux_sym_10678.AuxNs243 (AuxNs536 AuxNs210 pull)
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)
open Fintype (card)

theorem aux_lem_9038 : auxDef_2875 := by
  rintro hH hT - G G' hL hW hS h_step_44574 hK hA ι _ _ 𝒟 u g h_step_24746 F _ _ aux_sym_4448 J γ x τ aux_sym_5952 aux_sym_6647 hE hτ hγ h_step_5457
  by_contra hlt
  rw [not_lt] at hlt
  obtain ⟨d, hd⟩ : ∃ d, d = finrank ℚ F := ⟨_, rfl⟩
  rw [← hd] at aux_sym_4448 hlt
  have aux_sym_1538 : 1 ≤ d := hd ▸ Module.finrank_pos
  have hg1 : 1 ≤ g := aux_sym_1538.trans aux_sym_4448
  obtain ⟨t, h_step_25335, h_step_12634⟩ := hK ι 𝒟 g h_step_24746
  obtain ⟨a, ha⟩ : ∃ a : ℕ, a = g * (d * t * g + 1) := ⟨_, rfl⟩
  obtain ⟨e, k, h_step_44514, h_step_12634⟩ := h_step_12634 a
  obtain ⟨aux_sym_7356, hgs⟩ : ∃ aux_sym_7356 : ℕ, aux_sym_7356 = d + a + e + k + g := ⟨_, rfl⟩
  obtain ⟨bs, hbs⟩ : ∃ bs : ℕ, bs = G g + g + a + e + 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = d * (G g * g) := ⟨_, rfl⟩
  obtain ⟨aux_sym_6175, h_step_4176⟩ : ∃ aux_sym_6175 : ℕ, aux_sym_6175 = G aux_sym_7356 + g + 2 + bs + 2 * B + a * g + e * B := ⟨_, rfl⟩
  obtain ⟨ρ, hρ, hW'⟩ := hW d (ι ⊕ Fin 3) ({l // l ∉ 𝒟.T} ⊕ Fin 2) 2 1 aux_sym_6175 two_pos (by omega)
  set N := d + card (ι ⊕ Fin 3) + card ({l // l ∉ 𝒟.T} ⊕ Fin 2) + 2 + 1 + aux_sym_6175 with hN
  have h_step_16038 : G N * bs ≤ G' g := by
    refine (aux_le_lem_5801 hL.1 hg1 aux_sym_4448 h_step_25335 ha h_step_44514 hgs hbs hB h_step_4176 ?_).trans (hL.2 g)
    have h1 := h_step_24746.card_le
    have h2 : card {l // l ∉ 𝒟.T} ≤ card ι := Fintype.card_subtype_le _
    simp only [hN, Fintype.card_sum, Fintype.card_fin]
    omega
  have h_step_54600 : 1 ≤ aux_sym_7133 F := (hH F).1
  have h_step_2540 : ∀ y : 𝓞 F, 0 ≤ aux_sym_2211 y := fun y => ((hH F).2 y y).2.2.2.1
  have h_step_27925 : (1 : ℝ) ≤ G N := by
    have := hL.1.2 N
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (by positivity)).trans this
  obtain ⟨-, hJ1, h_step_13692, h_step_343⟩ := aux_le_lem_2402 (bs := (bs : ℝ)) hρ h_step_27925
    (by exact_mod_cast (by omega : 1 ≤ bs))
    (by exact_mod_cast h_step_16038) h_step_54600 aux_sym_5952
  have h_step_35628 : 0 < J := by linarith
  have h_step_31128 : ∀ l, 0 ≤ τ l := fun l =>
    (mul_nonneg_iff_of_pos_right h_step_35628).mp ((h_step_2540 (x l)).trans (hτ l).1)
  have h_step_12185 : ∀ n : ℕ, n ≤ aux_sym_6175 → ∀ r : ℝ, r ≤ n * J → r ≤ aux_sym_6175 * J := fun n hn r hr =>
    hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) h_step_35628.le)
  have h_step_9502 : aux_sym_2211 (aeval x 𝒟.E) ≤ G g * (g * J) := by
    have hb : aux_sym_388 g (rename Sum.inr 𝒟.E : MvPolynomial (Empty ⊕ ι) ℤ) :=
      (aux_lem_31905 ι (Empty ⊕ ι) g 0 𝒟.E 0).2.2.2.2.2.2.2.2.2.1 h_step_24746.fld_2385 Sum.inr
    have h := ((hS Empty ι _ g hb).2 F (fun c => c.elim) (g * J)
      (one_le_mul_of_one_le_of_one_le (by exact_mod_cast hg1) hJ1) (fun c => c.elim)).2 x
      (fun l => (hτ l).1.trans (mul_le_mul_of_nonneg_right (hτ l).2 h_step_35628.le))
    have e' : V.aux_sym_636 (fun c : Empty => c.elim) x (rename Sum.inr 𝒟.E) = aeval x 𝒟.E := by
      simp [V.aux_sym_636, eval₂_rename, aeval_def, algebraMap_int_eq]
    rwa [e'] at h
  obtain ⟨aux_sym_10622, h_step_35465, aux_sym_7333, h_step_31978, h_step_47385, h_step_427⟩ := finrank_norm_ne_zero_of_number_field_lem hH hE h_step_9502
  obtain ⟨M, hM⟩ : ∃ M : ℤ, M = Algebra.norm ℤ (aeval x 𝒟.E) := ⟨_, rfl⟩
  rw [← hM] at h_step_35465 aux_sym_7333 h_step_31978 h_step_47385
  rw [← hd] at h_step_47385 h_step_427
  have h_step_29197 : (d : ℝ) * (G g * (g * J)) = B * J := by rw [hB]; push_cast; ring
  rw [h_step_29197] at h_step_47385
  have h_step_51037 : aux_sym_2211 aux_sym_10622 ≤ ((2 * B : ℕ) : ℝ) * J := by push_cast; linarith
  obtain ⟨U, hU⟩ : ∃ U : 𝓞 F, U = x u ^ a * (M : 𝓞 F) ^ e := ⟨_, rfl⟩
  have h_step_50655 : aux_sym_2211 U ≤ ((a * g + e * B : ℕ) : ℝ) * J := by
    have h := ((hH F).2 (x u ^ a) ((M : 𝓞 F) ^ e)).1
    have ha' := aux_le_lem_2234 hH (x u) a
    have aux_sym_7719 := aux_le_lem_2234 hH (M : 𝓞 F) e
    have hxu := mul_le_mul_of_nonneg_left ((hτ u).1.trans (mul_le_mul_of_nonneg_right (hτ u).2
      h_step_35628.le)) (Nat.cast_nonneg (α := ℝ) a)
    have h_step_14710 := mul_le_mul_of_nonneg_left (h_step_31978 ▸ h_step_47385) (Nat.cast_nonneg (α := ℝ) e)
    rw [hU]
    push_cast
    linarith
  obtain ⟨z, hz⟩ : ∃ z : ι ⊕ Fin 3 → 𝓞 F, z = Sum.elim x ![aux_sym_10622, (M : 𝓞 F), U] := ⟨_, rfl⟩
  obtain ⟨τ', hτ'⟩ : ∃ τ' : ι ⊕ Fin 3 → ℝ, τ' = Sum.elim τ ![aux_sym_2211 aux_sym_10622 / J, aux_sym_17 M / J, aux_sym_2211 U / J] :=
    ⟨_, rfl⟩
  obtain ⟨h_step_7962, hγs⟩ : ∃ h_step_7962 : ℝ, h_step_7962 = d * (a * γ + t * g + e * τ' (.inr 1)) := ⟨_, rfl⟩
  have h_size : ∀ l, aux_sym_2211 (z l) ≤ τ' l * J ∧ τ' l ≤ aux_sym_6175 := by
    have aux_sym_2075 : ∀ (n : ℕ) (y : ℝ), n ≤ aux_sym_6175 → y ≤ n * J → y ≤ y / J * J ∧ y / J ≤ aux_sym_6175 :=
      fun n y hn hy => ⟨(div_mul_cancel₀ y h_step_35628.ne').ge, (div_le_iff₀ h_step_35628).mpr (h_step_12185 n hn y hy)⟩
    rw [hz, hτ']
    rintro (l | i)
    · exact ⟨(hτ l).1, (hτ l).2.trans (by exact_mod_cast (by omega : g ≤ aux_sym_6175))⟩
    · fin_cases i
      · exact aux_sym_2075 _ _ (by omega) h_step_51037
      · simpa [h_step_31978] using aux_sym_2075 B (aux_sym_17 M) (by omega) h_step_47385
      · exact aux_sym_2075 _ _ (by omega) h_step_50655
  have h_rel : ∀ q, (map (Int.castRingHom (𝓞 F)) (mvpolyDef_226 𝒟.rel 𝒟.E u a e q)).totalDegree ≤ aux_sym_6175 ∧
      (∀ m, aux_sym_2211 ((map (Int.castRingHom (𝓞 F)) (mvpolyDef_226 𝒟.rel 𝒟.E u a e q)).coeff m) ≤ ρ * J) ∧
      eval z (map (Int.castRingHom (𝓞 F)) (mvpolyDef_226 𝒟.rel 𝒟.E u a e q)) = 0 := by
    intro q
    have hq := of_mvpoly_lem_133 (h_step_44574 ι 𝒟 g h_step_24746).2.1 h_step_24746.fld_2385 u a e q
    rw [← hbs] at hq
    refine ⟨(Finset.sup_mono (support_map_subset _ _)).trans (hq.1.trans (by omega)),
      fun m => ?_, ?_⟩
    · rw [coeff_map, eq_intCast, ((hH F).2 0 0).2.2.2.2.2.2.2.2.2]
      exact (coeff_le_of_mvpoly_lem_17 hq m).trans h_step_343
    · rw [hz, hU]
      exact eval_eq_zero_of_number_field_mvpoly_lem _ _ u a e x aux_sym_10622 _ (fun i => aux_sym_6647 _ ⟨i, rfl⟩) h_step_35465 q
  have h_step_26490 : Algebra.norm ℤ (x u) ≠ 0 := by
    intro h0
    have h_step_17229 : aux_sym_17 0 = 0 := by simp [aux_sym_17]
    rw [h0, h_step_17229] at hlt
    have : 0 < ((d : ℝ) * γ + 1 / g) * J := mul_pos (add_pos_of_nonneg_of_pos
      (mul_nonneg (Nat.cast_nonneg _) hγ) (by positivity)) h_step_35628
    linarith
  have h_step_53456 : ∀ j < 1, (fun _ => 1) j ≤ aux_sym_6175 ∧ 0 ≤ (fun _ : ℕ => h_step_7962) j ∧
      (fun _ : ℕ => h_step_7962) j + 1 / (aux_sym_6175 : ℝ) ≤
      ((fun _ => 1 : ℕ → ℕ) j : ℝ) * (aux_sym_17 (Algebra.norm ℤ (z ((fun _ => .inr 2) j))) / J) := by
    intro j _
    have h_step_15990 : τ' (.inr 1) = aux_sym_17 M / J := by rw [hτ']; rfl
    refine ⟨show 1 ≤ aux_sym_6175 by omega, ?_, ?_⟩
    · rw [hγs, h_step_15990]
      have := aux_le_lem_8631 M
      positivity
    · have h_step_25586 : z (.inr 2) = U := by rw [hz]; rfl
      have h_step_40366 : Algebra.norm ℤ (M : 𝓞 F) = M ^ d := by
        rw [← eq_intCast (algebraMap ℤ     (𝓞 F)), Algebra.norm_algebraMap, RingOfIntegers.rank, hd]
      simp only [Nat.cast_one, one_mul]
      rw [h_step_25586, hU, map_mul, map_pow, map_pow, h_step_40366, aux_eq_lem_5897 h_step_26490 (pow_ne_zero _ aux_sym_7333),
        aux_eq_lem_15958 aux_sym_7333, le_div_iff₀ h_step_35628, hγs, h_step_15990]
      exact aux_le_lem_3933 ha (by omega)          (by omega) h_step_35628 hlt
  obtain ⟨p, hp, s, h_step_41104, hkp, aux_sym_8200, h_step_30039⟩ := hW' F hd.symm J z
    (fun q => map (Int.castRingHom (𝓞 F)) (mvpolyDef_226 𝒟.rel 𝒟.E u a e q)) (fun _ => .inr 2)
    (fun _ => 1) τ' (fun _ => h_step_7962) M h_step_13692 h_size h_rel h_step_53456 aux_sym_7333 (h_step_12185 _ (by omega) _ h_step_47385)
  have h_step_10309 : ∀ i, IsUnit (s i (aeval x 𝒟.E)) :=
    of_witt_number_field_lem s aux_sym_8200 _ (hM ▸ h_step_41104)
  have h_step_17445 : ∀ i, IsUnit (s i (M : 𝓞 F)) := fun i => by
    rw [map_intCast]
    exact witt_of_prime_lem_5 h_step_41104
  have h_step_4702 : ∀ i, wittMvpolyPrimeDef_5 (Set.range 𝒟.rel) 𝒟.E (fun l => s i (x l)) := fun i => by
    refine ⟨?_, ?_⟩
    · rintro _ ⟨l, rfl⟩
      rw [aeval_eq_of_mvpoly_ring_hom_lem_33, aux_sym_6647 _ ⟨l, rfl⟩, map_zero]
    · rw [aeval_eq_of_mvpoly_ring_hom_lem_33]
      exact coeff_ne_zero_lem_13 (h_step_10309 i)
  have hY : ∀ i : Fin d, ∃ Y B' : AuxNs536 (aux_sym_1256.aux_sym_7932 p) 2 ι,
      Y ∈ submoduleDef_45 p _ _ τ (a * γ + t * g) ∧ Y ∈ submoduleDef_45 p _ _ 1 k ∧ B' ∈ submoduleDef_45 p _ _ 1 k ∧
      aux_sym_9980 p _ 𝒟.E ^ e * (Y - aux_sym_9980 p _ (X u) ^ a * B') ∈ submoduleDef_32 p _ 𝒟.rel k ∧
      ev _ _ (fun l => s i (x l)) Y ≠ 0 := fun i => by
    obtain ⟨P, R, h_step_14665, hP1, hR1, hP0, hPR⟩ := h_step_5457 p (by omega) _ (h_step_4702 i)
    exact h_step_12634 p (aux_sym_1256.aux_sym_7932 p) (by omega) u τ g γ P R _ (fun l => ⟨h_step_31128 l, (hτ l).2⟩) h_step_14665 hP1
      hR1 hPR (h_step_4702 i) hP0
  choose Y B' h_step_49671 using hY
  have h_step_25844 : τ' ∘ Sum.inl = τ := by rw [hτ']; rfl
  have hmem := hA ι {l // l ∉ 𝒟.T} 𝒟.rel 𝒟.E u d a e k aux_sym_7356 (by omega)
    (h_step_24746.fld_2385.1.trans (by omega)) aux_sym_6175 (by omega) p (aux_sym_1256.aux_sym_7932 p) τ' (a * γ + t * g)
    (fun _ => h_step_7962) Y B' (fun i => ⟨h_step_25844 ▸ (h_step_49671 i).1, (h_step_49671 i).2.1, (h_step_49671 i).2.2.1, (h_step_49671 i).2.2.2.1⟩)
    (by rw [hγs])
  have h_step_17345 : (fun q : ({l // l ∉ 𝒟.T} ⊕ Fin 2) × Fin d => eval₂ ((WittVector.map C).comp (s q.2))
      (fun l => aux_sym_3790 p (fun _ => 2) (aux_sym_1256.aux_sym_7932 p) (l, q.2))
      (map (Int.castRingHom (𝓞 F)) (mvpolyDef_226 𝒟.rel 𝒟.E u a e q.1))) =
      fun q => aeval (fun l => aux_sym_3790 p (fun _ : (ι ⊕ Fin 3) × Fin d => 2) (aux_sym_1256.aux_sym_7932 p) (l, q.2))
        (mvpolyDef_226 𝒟.rel 𝒟.E u a e q.1) := by
    funext q
    rw [eval₂_map, aeval_def]
    congr 1
    exact RingHom.ext_int _ _
  have hzero' := h_step_30039 _ (by rw [h_step_17345]; exact hmem)
  refine (Finset.prod_ne_zero_iff.mpr fun i _ => ?_) ((map_prod _ _ _).symm.trans hzero')
  have aux_sym_3375 := ((hT p (aux_sym_1256.aux_sym_7932 p) 2).2.2.2.1 (fun l : ι => (Sum.inl l, i))
    (fun l l' h => Sum.inl_injective (Prod.ext_iff.mp h).1)).2.2.1 (aux_sym_1256.aux_sym_7932 p)
    (fun q => s q.2 (z q.1)) (Y i)
  rw [map_mul, map_pow, coeff_eq_lem_109, aux_sym_3375]
  refine mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ ?_)) ?_
  · have h_step_52167 : z (.inr 1) = (M : 𝓞 F) := by rw [hz]; rfl
    rw [h_step_52167]
    exact coeff_ne_zero_lem_13 (h_step_17445                       i)
  · have hx : (fun q => s q.2 (z q.1)) ∘ (fun l : ι => (Sum.inl l, i)) = fun l => s i (x l) := by
      rw [hz]; rfl
    rw [hx]
    exact (h_step_49671 i).2.2.2.2

end aux_sym_5167.aux_sym_3096.aux_sym_7037
