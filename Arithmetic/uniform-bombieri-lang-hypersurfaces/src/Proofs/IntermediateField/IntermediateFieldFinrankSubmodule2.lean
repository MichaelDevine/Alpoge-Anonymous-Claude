import Proofs.Derivation.DerivationSubmoduleRingHom2
set_option autoImplicit false

namespace AuxNs5267.aux_sym_9203.aux_sym_3759
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter aux_sym_10583 Submodule
noncomputable section
instance aux_lem_17346 : aux_sym_7723 𝕜 𝕜 := ⟨⟨∅, Subsingleton.elim _ _⟩, fun a _ => (⊥ : IntermediateField 𝕜 𝕜).algebraMap_mem a⟩
theorem prime_eventually_lem : ∀ᶠ p in aux_sym_8188, p.Prime := eventually_inf_principal.2 (.of_forall fun _ h => h)
theorem aux_lem_3110 : aux_sym_8188.NeBot := frequently_iff_neBot.1 (frequently_atTop.2 Nat.exists_infinite_primes)
section
variable {K K' : Type} [Field K] [Field K'] (W : ValuationSubring K) {W' : ValuationSubring K'}
theorem aux_eq_lem_8509 : aux_sym_4713 W 1 = 1 := (dif_pos W.one_mem).trans (map_one (IsLocalRing.residue W))
theorem aux_lem_27184 : Function.Surjective (aux_sym_4713 W) := fun a => by
  obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective (R := W) a
  exact ⟨b, dif_pos b.2⟩
theorem alg_hom_eq_lem_127 [Algebra K K'] [o : aux_sym_9773 W W'] (a : K) : algebraMap (aux_sym_5292 W) (aux_sym_5292 W') (aux_sym_4713 W a) = aux_sym_4713 W' (algebraMap K K' a) := o.aux_sym_2756.2 a
end

variable {W : aux_sym_7879 𝕜} (aux_sym_6199 : auxDef_10206 𝕜) (hW : aux_sym_22 W)
include aux_sym_6199 hW
section
variable {K K' τ : Type} [Field K] [Field K'] [Algebra 𝕜 K] [aux_sym_7723 𝕜 K] [Algebra 𝕜 K'] [aux_sym_7723 𝕜 K'] [Algebra K K']
  [IsScalarTower 𝕜 K K']
theorem eventually_prod_eq_of_submodule_lem (s : Finset τ) {U : τ → Submodule K K'} (f : ∀ i, (U i).FG) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)],
    aux_sym_2528 (W K p) (W K' p) (∏ i ∈ s, U i) = ∏ i ∈ s, aux_sym_2528 (W K p) (W K' p) (U i) := by
  induction s using Finset.cons_induction with
  | empty =>
    filter_upwards [(aux_sym_6199 W hW K K').2.2.1 {1} (Set.finite_singleton _)] with p h _
    rw [Finset.prod_empty, Finset.prod_empty, one_eq_span, h.1, Set.image_singleton, aux_eq_lem_8509, one_eq_span]
  | cons i s hi ih =>
    filter_upwards [ih, ((aux_sym_6199 W hW K K').2.2.2 _ _ (f i) (prod_mem_of_submodule_finset_lem_2 s f)).1] with p a b _
    rw [Finset.prod_cons, Finset.prod_cons, b.1, a]
variable (K) in
theorem eventually_eq_lem_48 {s : Set K'} (f : s.Finite) (j : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W K p) (W K' p)],
    aux_sym_2528 (W K p) (W K' p) (span K s ^ j) = span _ (aux_sym_4713 (W K' p) '' s) ^ j := by
  filter_upwards [eventually_prod_eq_of_submodule_lem aux_sym_6199 hW (Finset.range j) fun _ => fg_span (R := K) f, (aux_sym_6199 W hW K K').2.2.1 s f] with p a b _
  have := a
  rwa [Finset.prod_const, Finset.prod_const, Finset.card_range, b.1] at this
end

variable {ν : AuxStruct196} {Ω Y R L : Type} [Field Ω] [Field Y] [Field R] [Field L] [Algebra Ω R] [Algebra Ω Y] [Algebra Y R] [Algebra Ω L]
  [Algebra 𝕜 Ω] [aux_sym_7723 𝕜 Ω] [Algebra 𝕜 Y] [aux_sym_7723 𝕜 Y] [Algebra 𝕜 R] [aux_sym_7723 𝕜 R] [Algebra 𝕜 L] [aux_sym_7723 𝕜 L] {S : aux_sym_2788 ν Ω Y R} {m l : ℕ} (ι : Fin m → R →ₐ[Ω] L)
omit [Field Y] [Algebra Ω Y] [Algebra Y R] [Algebra 𝕜 Ω] [aux_sym_7723 𝕜 Ω] [Algebra 𝕜 Y] [aux_sym_7723 𝕜 Y] [Algebra 𝕜 R] [aux_sym_7723 𝕜 R] in
variable (S) in
theorem alg_hom_eventually_lem (X : Fin l → R) (j j' : ℕ) : ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W 𝕜 p) (W L p)], aux_sym_2528 (W 𝕜 p) (W L p) (S.G ι 𝕜 X j j') =
    span _ (insert 1 (Set.range (aux_sym_4713 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j * ∏ i, span _ (Set.range (aux_sym_4713 (W L p) ∘ ι i ∘ X)) ^ j' := by
  have f := (Set.finite_range (algebraMap Ω L ∘ S.t)).insert 1
  have g := fun i => (fg_span (R := 𝕜) (Set.finite_range (ι i ∘ X))).pow j'
  filter_upwards [((aux_sym_6199 W hW 𝕜 L).2.2.2 _ _ ((fg_span f).pow j) (prod_mem_of_submodule_finset_lem_2 Finset.univ g)).1, eventually_eq_lem_48 aux_sym_6199 hW 𝕜 f j,
    eventually_prod_eq_of_submodule_lem aux_sym_6199 hW Finset.univ g, eventually_all.2 fun i => eventually_eq_lem_48 aux_sym_6199 hW 𝕜 (Set.finite_range (ι i ∘ X)) j'] with p a b c d _
  rw [aux_sym_2788.G, a.1, b, c, Set.image_insert_eq, aux_eq_lem_8509, ← Set.range_comp]
  exact congrArg _ (Finset.prod_congr rfl fun i _ => by rw [d i, ← Set.range_comp])

theorem aux_sym_27 [IsScalarTower 𝕜 Ω L] (rat : auxDef_4220) (sec : auxDef_4329) (aux_sym_1704 : auxDef_11956 𝕜) (h : S.AuxNs149 𝕜) {a n e s c r : ℕ} (f : S.aux_sym_142 a n e) {X : Fin l → R}
    (hX : span Ω (Set.range X) * S.V ^ c = S.V ^ (s + c)) (hr : c + ν.κ + 1 ≤ a * r) :
    ∀ᶠ p in aux_sym_8188, ∀ [aux_sym_9773 (W 𝕜 p) (W L p)] [aux_sym_9773 (W Ω p) (W L p)] C, AuxNs720 p (aux_sym_4713 (W L p) ∘ S.Z ι) C → ∀ j, p = s * j + r →
      span (aux_sym_5292 (W Ω p)) (C '' (aux_sym_2528 (W 𝕜 p) (W L p) (S.G ι 𝕜 X (ν.q * s) a) ^ j *
        aux_sym_2528 (W 𝕜 p) (W L p) (S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) :)) =
      aux_sym_2528 (W Ω p) (W L p) (∏ i, (S.E n a).map (ι i).toLinearMap) := by
  have := h.aux_sym_8248
  obtain ⟨-, _, _⟩ := h.tow
  have hι : ∀ i, ∀ᶠ p in aux_sym_8188, ∃ β, aux_sym_1872 (W R p) (W L p) (ι i : R →+* L) β := fun i => by
    letI := (ι i : R →+* L).toAlgebra
    have : IsScalarTower 𝕜 R L := .of_algebraMap_eq fun c => (((ι i).restrictScalars 𝕜).commutes c).symm
    exact (aux_sym_6199 W hW R L).1.mono fun p h => h.1.elim fun o => ⟨o.β, o.aux_sym_2756⟩
  have fx := Set.finite_range S.x
  filter_upwards [eventually_all.2 hι, (aux_sym_6199 W hW Ω R).1, (aux_sym_6199 W hW Ω Y).1, (aux_sym_6199 W hW Y R).1, (aux_sym_6199 W hW 𝕜 Ω).1, (aux_sym_6199 W hW 𝕜 Y).1,
    (aux_sym_6199 W hW 𝕜 R).1, aux_sym_1704 W hW ν a n e Ω Y R S h f, (rat ν a n e).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop), prime_eventually_lem,
    alg_hom_eventually_lem aux_sym_6199 hW S ι X (ν.q * s) a, alg_hom_eventually_lem aux_sym_6199 hW S ι S.x (ν.q * r) (a * r - (ν.κ + 1)),
    eventually_prod_eq_of_submodule_lem aux_sym_6199 hW Finset.univ fun i => (aux_lem_14502 (S := S) n a).map (ι i).toLinearMap,
    ((aux_sym_6199 W hW Ω R).2.2.2 _ _ (fg_span (Set.finite_range X)) ((fg_span fx).pow c)).1, (aux_sym_6199 W hW Ω R).2.2.1 _ (Set.finite_range X),
    eventually_eq_lem_48 aux_sym_6199 hW Ω fx c, eventually_eq_lem_48 aux_sym_6199 hW Ω fx (s + c)] with p hβ aux_sym_9003 aux_sym_6212 aux_sym_2337 aux_sym_4882 aux_sym_2799 aux_sym_10425 sp aux_sym_638 hp g1 g2 aux_sym_8244 aux_sym_8407 aux_sym_6691 aux_sym_5404 aux_sym_9087 _ _ C hC j hj
  obtain ⟨⟨_⟩, -⟩ := aux_sym_9003
  obtain ⟨⟨_⟩, -⟩ := aux_sym_6212
  obtain ⟨⟨_⟩, -⟩ := aux_sym_2337
  obtain ⟨⟨_⟩, -⟩ := aux_sym_4882
  obtain ⟨⟨_⟩, -⟩ := aux_sym_2799
  obtain ⟨⟨_⟩, _, _⟩ := aux_sym_10425
  obtain ⟨S', ok, aux_sym_4002, aux_sym_4369, aux_sym_5223, ex, aux_sym_801⟩ := sp
  choose β hβ using hβ
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin m → aux_sym_5292 (W R p) →ₐ[aux_sym_5292 (W Ω p)] aux_sym_5292 (W L p), ∀ i g, ι' i (aux_sym_4713 _ g) = aux_sym_4713 _ (ι i g) :=
    ⟨fun i => ⟨β i, fun c => by
      obtain ⟨c, rfl⟩ := aux_lem_27184 _ c
      rw [alg_hom_eq_lem_127, alg_hom_eq_lem_127]
      exact ((hβ i).2 _).trans (congrArg _ ((ι i).commutes c))⟩, fun i => (hβ i).2⟩
  haveI : IsScalarTower (aux_sym_5292 (W 𝕜 p)) (aux_sym_5292 (W Ω p)) (aux_sym_5292 (W L p)) := .of_algebraMap_eq fun c => by
    obtain ⟨c, rfl⟩ := aux_lem_27184 _ c
    rw [alg_hom_eq_lem_127, alg_hom_eq_lem_127, alg_hom_eq_lem_127, ← IsScalarTower.algebraMap_apply]
  have e1 : algebraMap _ (aux_sym_5292 (W L p)) ∘ S'.t = aux_sym_4713 _ ∘ algebraMap Ω L ∘ S.t := by
    rw [aux_sym_4369]
    exact funext fun i => alg_hom_eq_lem_127 _ _
  have h_step_37178 : ∀ {l : ℕ} (X : Fin l → R) j j', S'.G ι' (aux_sym_5292 (W 𝕜 p)) (aux_sym_4713 _ ∘ X) j j' =
      span _ (insert 1 (Set.range (aux_sym_4713 (W L p) ∘ algebraMap Ω L ∘ S.t))) ^ j *
        ∏ i, span _ (Set.range (aux_sym_4713 (W L p) ∘ ι i ∘ X)) ^ j' := fun X j j' => by
    have e2 : ∀ i, ι' i ∘ aux_sym_4713 _ ∘ X = aux_sym_4713 _ ∘ ι i ∘ X := fun i => funext fun k => hι' i _
    simp only [aux_sym_2788.G, e1, e2]
  have eZ : aux_sym_4713 (W L p) ∘ S.Z ι = S'.Z ι' := funext fun i => by
    rcases i with i | ⟨i, k⟩
    · exact (congrFun e1 i).symm
    · change aux_sym_4713 _ (ι i (algebraMap Y R (S.y k))) = ι' i (algebraMap _ _ (S'.y k))
      rw [aux_sym_5223, Function.comp_apply, alg_hom_eq_lem_127, hι']
  have aux_sym_10544 : S'.V = span _ (aux_sym_4713 (W R p) '' Set.range S.x) := by rw [aux_sym_2788.V, ex, Set.range_comp]
  have := sec ν p a n hp (aux_sym_5292 (W 𝕜 p)) _ _ _ S' ok (aux_sym_638 hp _ _ _ _ S' ok aux_sym_4002) (aux_sym_5292 (W L p)) m ι' l (aux_sym_4713 _ ∘ X) s c j r C (eZ ▸ hC)
    (by rw [aux_sym_10544, Set.range_comp, ← aux_sym_6691.1, ← aux_sym_5404, ← aux_sym_9087, ← aux_sym_8407.1]; exact congrArg _ hX) hj hr
  rw [g1, g2, ← h_step_37178, ← h_step_37178, ← ex, this, aux_sym_8244]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [aux_sym_801, aux_sym_2528, aux_sym_2528, Submodule.map_span, map_coe, Set.image_image, Set.image_image]
  exact congrArg _ (Set.image_congr fun g _ => hι' i g)
end
end AuxNs5267.aux_sym_9203.aux_sym_3759

namespace AuxNs5267.aux_sym_9203
open AuxNs5267.aux_sym_2504 hiding aux_sym_7723 aux_sym_7879 aux_sym_22 auxDef_229 auxDef_13107 auxDef_10206 traceFinrankEventuallyDef auxDef_11956 aux_sym_8606 aux_sym_4569 auxDef_10322 auxDef_7877 auxDef_663 AuxNs4361 AuxNs251 algHomProdDef_2 auxDef_5524 auxDef_8442
variable {𝕜 : Type} [Field 𝕜] [CharZero 𝕜] [Algebra.IsAlgebraic ℚ 𝕜]
open Filter aux_sym_10583 Submodule aux_sym_3759
theorem aux_lem_27418 : auxDef_5524 𝕜 := by
  rintro aux_sym_646 rat sec ⟨W, hW⟩ aux_sym_6199 aux_sym_6815 aux_sym_1704 con val cut aux_sym_6384 ν a n e Ω Y R _ _ _ _ _ _ _ _ _ _ _ _ S h f L _ _ _ _ _ m ι l X s c l' b
    ⟨D₀, h_step_35887⟩ hs hX
    hb aux_sym_5331
  have hI : ∀ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), c + ν.κ + 1 ≤ a * r := fun r hr =>
    (Finset.mem_Ico.1 hr).1.trans (Nat.le_mul_of_pos_left r (Nat.succ_pos'.trans_le f.le))
  have aux_sym_3555 := (eventually_all_finset _).2 fun r hr => aux_sym_27 aux_sym_6199 hW ι rat sec aux_sym_1704 h f hX (hI r hr)
  have fU := prod_mem_of_submodule_finset_lem_2 Finset.univ fun i => (aux_lem_14502 (S := S) n a).map (ι i).toLinearMap
  have aux_sym_6904 := aux_lem_20347 (k := 𝕜) (S := S) ι X (ν.q * s) a
  have aux_sym_3413 := fun r => aux_lem_20347 (k := 𝕜) (S := S) ι S.x (ν.q * r) (a * r - (ν.κ + 1))
  have aux_sym_8854 := fun O u i D fr aux_sym_3308 w e => aux_sym_144 (O := O) (u := u) (D := D) (i := i) ι aux_sym_6384 h fr aux_sym_3308 hs hb aux_sym_5331 (w := w) e
    fun r hr => (Nat.add_le_add_right (Nat.le_add_left _ c) 1).trans (hI r hr)
  have hp : ∀ᶠ p in aux_sym_8188, ∃ j, ∃ r ∈ Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s), p = s * j + r :=
    ((eventually_ge_atTop (c + ν.κ + 1)).filter_mono (inf_le_left : aux_sym_8188 ≤ atTop)).mono fun p hp =>
      ⟨(p - (c + ν.κ + 1)) / s, c + ν.κ + 1 + (p - (c + ν.κ + 1)) % s,
        Finset.mem_Ico.2 ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (Nat.mod_lt _ hs) _⟩, by
          have := Nat.div_add_mod (p - (c + ν.κ + 1)) s
          omega⟩
  generalize Finset.Ico (c + ν.κ + 1) (c + ν.κ + 1 + s) = I at *
  generalize ∏ i, (S.E n a).map (ι i).toLinearMap = U at *
  have h_step_22266 : aux_sym_8606 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) U := by
    filter_upwards [aux_sym_3555, (aux_sym_6199 W hW Ω L).1] with p aux_sym_5381 o _ C hC j r hr hj g hg
    obtain ⟨⟨_⟩, -⟩ := o
    obtain ⟨g', a1, -, a2⟩ := ((aux_sym_6199 W hW Ω L).2.1 p U (C g)).1 ((aux_sym_5381 r hr C hC j hj).le (subset_span ⟨g, hg, rfl⟩))
    exact ⟨g', a1, a2⟩
  obtain ⟨M₀, f₀, g₀⟩ := con W hW L _ _ D₀ s _ I _ h_step_35887 hs aux_sym_6904 aux_sym_3413
  obtain ⟨M, ⟨⟨aux_sym_6060, aux_sym_2908, aux_sym_3479⟩, aux_sym_6281⟩⟩ := exists_minimalFor_of_wellFoundedLT (fun M : Submodule 𝕜 L => M.FG ∧ (M : Set L) ⊆ U ∧
    aux_sym_8606 W (S.Z ι) s (S.G ι 𝕜 X (ν.q * s) a) I (fun r => S.G ι 𝕜 S.x (ν.q * r) (a * r - (ν.κ + 1))) M) (fun M => Module.finrank 𝕜 M)
    ⟨M₀ ⊓ U.restrictScalars 𝕜, f₀.of_le inf_le_left, fun _ h => h.2, cut W hW L _ _ D₀ s _ I _ h_step_35887 hs aux_sym_6904 aux_sym_3413 M₀ Ω U f₀ fU g₀ h_step_22266⟩
  refine ⟨M, le_antisymm (span_le.2 aux_sym_2908) ?_, fun g hg O u i D fr aux_sym_3308 => ?_⟩
  · have h_step_28312 : (span Ω (M : Set L)).FG := by
      obtain ⟨t, rfl⟩ := aux_sym_6060
      rw [span_span_of_tower]
      exact ⟨t, rfl⟩
    have := aux_lem_3110
    obtain ⟨p, aux_sym_5381, ⟨⟨_⟩, -⟩, ⟨⟨_⟩, _, _⟩, aux_sym_5336, aux_sym_5555, pp, gp, j, r, hr, hj⟩ := (aux_sym_3555.and ((aux_sym_6199 W hW Ω L).1.and ((aux_sym_6199 W hW 𝕜 L).1.and
      (((aux_sym_6199 W hW Ω L).2.2.2 _ _ fU h_step_28312).1.and (((aux_sym_6815 W hW L L).2 _ _ D₀ h_step_35887).and (prime_eventually_lem.and (Eventually.and aux_sym_3479 hp))))))).exists
    obtain ⟨D', fr', -⟩ := aux_sym_5555
    obtain ⟨C, hC⟩ := aux_sym_646 p (aux_sym_5292 (W 𝕜 p)) _ _ _ D' pp fr'
    refine aux_sym_5336.2.2 ((aux_sym_5381 r hr C hC j hj).ge.trans (span_mono ?_))
    rintro _ ⟨g, hg, rfl⟩
    exact Set.image_mono subset_span (gp C hC j r hr hj g hg)
  · obtain ⟨w, e⟩ := O.valuation_surjective (max 1 (aux_sym_9734 O (algebraMap Ω L ∘ b)) ^ ((ν.q + 1) * s) * ∏ j, aux_sym_9734 O (ι j ∘ X) ^ a)
    obtain ⟨aux_sym_6643, al⟩ := aux_sym_8854 O u i D fr aux_sym_3308 w e
    refine (val W hW L _ _ D₀ s _ I _ h_step_35887 hs aux_sym_6904 aux_sym_3413 M O u i D w aux_sym_6060 aux_sym_3479 fr aux_sym_3308 aux_sym_6643 al g hg).elim (·.trans_eq e) fun ⟨M', lt, g'⟩ => ?_
    have := Module.Finite.iff_fg.2 aux_sym_6060
    have a1 := finrank_lt_finrank_of_lt lt
    exact absurd (aux_sym_6281 ⟨aux_sym_6060.of_le lt.le, Set.Subset.trans lt.le aux_sym_2908, g'⟩ a1.le) a1.not_ge
end AuxNs5267.aux_sym_9203
