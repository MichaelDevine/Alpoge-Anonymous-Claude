import Proofs.Scheme.SchemeNumberFieldFilterEq
import Proofs.Scheme.SchemeNumberFieldFinrank4
import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace34

namespace aux_sym_5167.AuxNs2369.AuxNs5212
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential Height AuxNs409 AuxStruct314
open AuxNs2369.aux_sym_126

def numberFieldFinsetCardDef_14 (Φ : AuxStruct314) (U : Φ.X.Opens) (S : Φ.K → Set Φ.K) (m : ℕ) : Prop := ∀ N : ℕ+, ∃ (M : ℕ) (N' : ℕ+),
  ∀ (E : Type) [Field E] [NumberField E] (φ : Φ.aux_sym_2892 E) (τ κ : φ.C.field), φ.AuxNs2025 (κ • D E _ τ) →
    ∃ Z : Finset (φ.C.field × φ.C.field), Z.card ≤ M ∧ (∀ z ∈ Z, finrankDef_53 E τ M z) ∧ ∀ β (η : Φ.K) η', aux_decl_937 β →
      AuxNs314 φ.q (β N) U (S η) → algHomDef_4 φ.q (η / Φ.c (aux_sym_234 φ.q) ^ m) η' →
        ∃ z ∈ Z, η' * κ ^ m * (z.1 / z.2) ^ m ∈ β (N * N')

theorem aux_lem_28777 {Φ : AuxStruct314} {U : Φ.X.Opens} {S : Φ.K → Set Φ.K} {V : Φ.T.Opens} {g : Set Γ(Φ.T, V)}
    {m : ℕ} (fin : g.Finite) (h : numberFieldFinsetCardDef_10 Φ U S g m) : numberFieldFinsetCardDef_14 Φ U S m := by
  classical
  intro N
  obtain ⟨M, N', hM⟩ := h N
  refine ⟨M, N', fun E _ _ φ τ κ hκ => ?_⟩
  have hfin : (⋃ a ∈ g, {γ | schemeDef_249 φ.t a γ}).Finite := fin.biUnion fun a _ =>
    Set.Subsingleton.finite fun γ ⟨_, h₁⟩ γ' ⟨_, h₂⟩ => h₁.symm.trans h₂
  obtain ⟨H, hH⟩ := (hfin.image logHeight₁).bddAbove
  obtain ⟨Z, h1, h2, h3⟩ := hM E φ τ κ (max 0 H) (le_max_left _ _) hκ fun a ha γ hγ =>
    (hH ⟨γ, Set.mem_biUnion ha hγ, rfl⟩).trans (le_max_right _ _)
  refine ⟨Z.image fun z => (z.1, z.2.1), Finset.card_image_le.trans h1, fun z hz => ?_, fun β η η' hβ hb hη => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨(h2 w hw).1, (h2 w hw).2.1, (h2 w hw).2.2.1⟩
  · obtain ⟨z, hz, hf⟩ := h3 β η η' hβ hb hη
    exact ⟨_, Finset.mem_image_of_mem _ hz, hf.elim (·.2.1) (·.2.1)⟩

open AuxNs1714 in
theorem aux_lem_31977 (hK : AuxStruct341) (Φ : AuxStruct314) (P : Φ.AuxNs4935) (U : Φ.X.Opens) (a : P.B) (m : ℕ) (h_step_33826 : U ≤ P.U)
    (hu : ∀ z ∈ U, AuxNs5534 z (P.ι (P.δ a))) :
    numberFieldFinsetCardDef_14 Φ U (fun η => {η * P.ι a ^ m / (P.e * P.ι (P.δ a)) ^ m}) m := by
  intro N
  obtain ⟨d, hd⟩ := hK.fld_1927 _ _ P.δ P.fld_2489 a
  refine ⟨d + 1, N, fun E _ _ φ τ κ aux_sym_4336 => ?_⟩
  by_cases hU : aux_sym_234 φ.q ∈ U
  swap
  · exact ⟨∅, by simp, by simp, fun β η η' _ hb _ => absurd hb.1 hU⟩
  obtain ⟨t, ρ, hres⟩ := (hK.fld_1438 Φ E φ P.toAuxStruct203).1 (h_step_33826 hU)
  obtain ⟨hgen, -⟩ := (hK.fld_1438 Φ E φ P.toAuxStruct203).2 t ρ hres
  have hV := hK.fld_782
  have h_step_12282 := P.unit _ (h_step_33826 hU)
  obtain ⟨he, hc⟩ := div_ne_zero_iff.1 h_step_12282.1
  obtain ⟨ε, hε⟩ := aux_exists_lem_69 h_step_12282.2.1
  have hε0 := (aux_sym_6685 hV hε).2 h_step_12282
  have hδ := (aux_sym_6685 hV (hres.2.2 (P.δ a))).2 (hu _ hU)
  have hκ : κ ≠ 0 := fun h => aux_sym_4336.1 (by rw [h, zero_smul])
  have aux_sym_1515 := aux_lem_10141 (hres.2.2 (P.δ a)) hε
  refine ⟨{(ρ a, ρ (P.δ a) * ε * κ)}, by simp, fun z hz => ?_,
    fun β η η' hβ hb hη => ⟨_, Finset.mem_singleton_self _, ?_⟩⟩
  · obtain rfl := Finset.mem_singleton.1 hz
    refine ⟨?_, mul_ne_zero (mul_ne_zero hδ hε0) hκ, (hd E _ t ρ hgen hδ).2.trans d.le_succ⟩
    refine (aux_sym_4336.2 _ _ _ _ ?_ (hres.2.2 a) aux_sym_1515).trans (smul_smul _ _ _)
    rw [AuxNs215, mul_assoc, div_mul_cancel₀ _ hc]
    exact P.slope a
  · obtain ⟨w, hw1, aux_sym_5848⟩ := hb.2 _ rfl
    have h1 : w * (ρ (P.δ a) * ε) ^ m = η' * ρ a ^ m := by
      refine aux_eq_lem_5790 hV (aux_lem_10141 aux_sym_5848 (aux_lem_26912 aux_sym_1515 _)) ?_
      convert aux_lem_10141 hη (aux_lem_26912 (hres.2.2 a) m) using 1
      have := (hu _ hU).1
      rw [mul_pow, mul_pow, div_pow]
      field_simp
    have h2 : η' * κ ^ m * (ρ a / (ρ (P.δ a) * ε * κ)) ^ m = w := by
      rw [div_pow, mul_pow _ κ, ← mul_div_assoc,
        div_eq_iff (mul_ne_zero (pow_ne_zero _ (mul_ne_zero hδ hε0)) (pow_ne_zero _ hκ))]
      linear_combination (-κ ^ m) * h1
    dsimp only
    rw [h2]
    exact hβ.mono _ _ hw1

theorem i_sup_eq_lem_10 (b : AuxStruct341) (R : AuxNs304) (p : auxDef_4456) (Φ : AuxStruct323) :
    ∃ (ν : ℕ) (U : Fin ν → Φ.X.Opens), ⨆ j, U j = ⊤ ∧ ∀ j, IsAffineOpen (U j) ∧ ∀ m, ∃ S,
      numberFieldFinsetCardDef_14 Φ.toAuxStruct314 (U j) S m ∧
        ∀ η, (S η).Finite ∧ ∀ z ∈ U j, η / Φ.aux_decl_95 z ^ m ∈ aux_sym_5398 z → S η ⊆ aux_sym_5398 z := by
  obtain ⟨ν, U, P, a, hU, h⟩ := R Φ
  refine ⟨ν, U, hU, fun j => ⟨(h j).1, fun m => ?_⟩⟩
  obtain ⟨-, le, u, c⟩ := h j
  have r : ∀ z ∈ U j, ∀ s, (P j).ι s ∈ aux_sym_5398 z := fun z hz s => ((b.fld_1671 Φ.X).2.2 _ (P j).mem s z (le hz)).1
  have key : ∀ η, ∀ z ∈ U j, η / Φ.aux_decl_95 z ^ m ∈ aux_sym_5398 z →
      η * (P j).ι (a j) ^ m / (P j).e ^ m ∈ aux_sym_5398 z := fun η z hz H => by
    have v := (P j).unit z (le hz)
    obtain ⟨e0, c0⟩ := div_ne_zero_iff.1 v.1
    have aux_sym_1305 := (div_ne_zero_iff.1 (u z hz).1).2
    convert mul_mem (mul_mem H (pow_mem v.2.2 m)) (pow_mem (u z hz).2.1 m) using 1
    rw [AuxStruct323.aux_decl_95, inv_div, div_pow, div_pow, div_pow]
    field_simp
  rcases c with c | c
  · refine ⟨_, aux_lem_28777 (P j).finite (p _ (P j) (U j) _ le), fun η =>
      ⟨((((Set.finite_range _).union (Set.finite_range _)).union
        ((P j).finite.image2 _ Set.finite_univ)).image _).insert _, fun z hz H => ?_⟩⟩
    rintro _ (rfl | ⟨s, -, rfl⟩)
    · have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
      rwa [inv_pow, ← div_eq_mul_inv, div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (c z hz).1)] at this
    · exact r z hz s
  · refine ⟨_, aux_lem_31977 b _ (P j) (U j) (a j) _ le c, fun η => ⟨Set.toFinite _, fun z hz H => ?_⟩⟩
    rintro _ rfl
    have := mul_mem (key η z hz H) (pow_mem (c z hz).2.2 m)
    rwa [inv_pow, ← div_eq_mul_inv, div_div, ← mul_pow] at this

open AuxNs66 in
theorem aux_lem_6754 : AuxStruct341 → auxDef_1580 → AuxNs304 → auxDef_4456 → numberFieldDef_52 := by
  classical
  intro hK hE hR hP Φ ν ν' s r k ha hs
  obtain ⟨cf, cl, hf⟩ := hE Φ
  choose O j hO hj hreg using hK.fld_328 Φ.X ν ν' Φ.aux_decl_95 s r k cl hs
  have : CompactSpace Φ.X := QuasiCompact.compactSpace_of_compactSpace (Φ.π ≫ Φ.b)
  obtain ⟨m, hm, μ, W, V, η, hW, hη⟩ := hK.fld_2617 Φ.X Φ.T Φ.π Φ.aux_decl_95 O cl (fun y => by
    obtain ⟨m, hm, V, s, h1, h2, h3⟩ := ha ⊤ y trivial
    exact ⟨m, hm, V, s, h1, fun z hz => (h3 z hz).1, h2⟩) hO
  choose y hy using fun i => (hη i).1
  obtain ⟨μ', U, hU, hcell⟩ := i_sup_eq_lem_10 hK hR hP Φ
  choose S hS hS' using fun j => (hcell j).2 m
  have hunit : ∀ i, ∀ z ∈ W i, AuxNs5534 z (η i / Φ.aux_decl_95 z ^ m) := fun i => (hη i).2.2.2.2
  have h_step_17180 : ∀ i z, Φ.π z ∈ V i → η i / Φ.aux_decl_95 z ^ m ∈ aux_sym_5398 z := fun i => (hη i).2.2.2.1
  obtain ⟨N₁, hN⟩ := hK.fld_744 Φ.toAuxStruct314 _ _ W V U
    (fun i => Set.range fun i' => s i' ^ m / (r (j (y i)) ^ m * η i ^ k))
    (fun i j => S j (η i)) hW hU
    (fun i => ⟨(hη i).2.1, (hη i).2.2.1, Set.finite_range _, by
      rintro _ ⟨i', rfl⟩ z hz
      exact hreg _ z (hy i hz) m _ i' (hunit i z hz)⟩)
    fun i j => ⟨(hcell j).1, (hS' j _).1, fun f hf z hz => (hS' j _).2 z hz.1 (h_step_17180 i z hz.2) hf⟩
  choose M N' hM using fun j => hS j N₁
  refine ⟨m, hm, ∑ j, M j, N₁ * ∏ j, N' j, fun E _ _ φ x a b h2 ha hb => ?_⟩
  have ht : (x.1 ≫ φ.i) ≫ Φ.π = φ.t := by
    rw [Category.assoc, φ.isPullback.w, ← Category.assoc, x.2, Category.id_comp]
  have hq : φ.q ≫ Φ.π = spec (algebraMap E φ.C.field) ≫ (x.1 ≫ φ.i) ≫ Φ.π := by
    rw [ht, Category.assoc, φ.isPullback.w, ← Category.assoc, (hK.fld_667 E φ.C).1]
  have hw : aux_sym_234 (x.1 ≫ φ.i) = φ.i x.aux_decl_415 := Scheme.Hom.comp_apply _ _ _
  have hπ : ∀ z, Φ.π (φ.i z) = aux_sym_234 φ.t := fun z => by
    rw [← Scheme.Hom.comp_apply, φ.isPullback.w, Scheme.Hom.comp_apply]
    exact congrArg _ ((inferInstance : Subsingleton (PrimeSpectrum E)).elim _ _)
  have hgen : φ.i (genericPoint φ.C.X) ∉ Set.range Φ.z := fun h => h2
    (((genericPoint_specializes x.aux_decl_415).map φ.i.continuous).mem_closed Φ.z.isClosedEmbedding.isClosed_range h)
  obtain ⟨τ, κ, l, hτ, hl, hκ, h_step_6366⟩ := hK.fld_2007 _ E φ x
  obtain ⟨l₀, hl₀, aux_sym_8526⟩ := hK.fld_1386 Φ.X ν ν' Φ.aux_decl_95 s r k cl hs E _ a b m ha hb
  choose Z aux_sym_5944 hZ' h_step_32611 using fun j => hM j E φ τ κ hκ
  have hfw : AuxNs5534 (aux_sym_234 (x.1 ≫ φ.i)) (Φ.f (aux_sym_234 (x.1 ≫ φ.i))) := (hf _).2.2 (by rwa [hw])
  obtain ⟨ε, hε, hε'⟩ := aux_lem_5143 (f := (Φ.f (aux_sym_234 (x.1 ≫ φ.i)))⁻¹) hK.fld_782
    ⟨inv_ne_zero hfw.1, hfw.2.2, by rw [inv_inv]; exact hfw.2.1⟩
  have key : ∀ i : {i // aux_sym_234 (x.1 ≫ φ.i) ∈ W i}, ∃ η' A,
      algHomDef_4 φ.q (η i / Φ.c (aux_sym_234 φ.q) ^ m) η' ∧
      algHomDef_4 (x.1 ≫ φ.i) (η i / Φ.aux_decl_95 (aux_sym_234 (x.1 ≫ φ.i)) ^ m) A ∧
      AuxNs6166 x (φ.i ⁻¹' Set.range Φ.z) m τ (η' * κ ^ m) (A * ε ^ m * l ^ m) := fun ⟨i, hi⟩ => by
    have hr : ∀ z ∉ φ.i ⁻¹' Set.range Φ.z, η i / Φ.c (φ.i z) ^ m ∈ aux_sym_5398 (φ.i z) := fun z hz => by
      have hu := (hf (φ.i z)).2.2 hz
      have aux_sym_6589 : Φ.π (φ.i z) ∈ V i := by
        rw [hπ, ← hπ x.aux_decl_415, ← hw]
        exact (hη i).2.1 hi
      convert mul_mem (h_step_17180 i _ aux_sym_6589) (pow_mem hu.2.2 m) using 1
      have := hu.1
      have := (hK.fld_2580 Φ.toAuxStruct314 (φ.i z)).1
      rw [AuxStruct323.aux_decl_95, div_pow, inv_pow]
      field_simp
    obtain ⟨η', aux_sym_600⟩ := aux_exists_lem_69 (p := φ.q) (f := η i / Φ.c (aux_sym_234 φ.q) ^ m) (by
      rw [show aux_sym_234 φ.q = _ from (hK.fld_1574 _ _ φ.i).1]
      exact hr _ hgen)
    obtain ⟨A, h_step_37854, hA⟩ := aux_lem_5143 hK.fld_782 (hunit i _ hi)
    refine ⟨η', A, aux_sym_600, hA, h_step_6366 _ m _ _ _ hr aux_sym_600 ?_ (mul_ne_zero h_step_37854 (pow_ne_zero _ hε))⟩
    convert aux_lem_10141 hA (aux_lem_26912 hε' m) using 1
    have := hfw.1
    have := (hK.fld_2580 Φ.toAuxStruct314 (aux_sym_234 (x.1 ≫ φ.i))).1
    rw [AuxStruct323.aux_decl_95, div_pow, inv_pow]
    field_simp
  choose η' A aux_sym_600 hA hY using key
  refine ⟨τ, l₀ * (ε ^ m * l ^ m) ^ k, Set.range fun i => (η' i * κ ^ m, A i * ε ^ m * l ^ m),
    Finset.univ.biUnion Z, hτ,
    mul_ne_zero hl₀ (pow_ne_zero _ (mul_ne_zero (pow_ne_zero _ hε) (pow_ne_zero _ hl))), Set.finite_range _, ?_,
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun j _ => aux_sym_5944 j), fun z hz => ?_, fun β hβ => ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hY i
  · obtain ⟨j, -, hz⟩ := Finset.mem_biUnion.1 hz
    obtain ⟨t1, t2, aux_sym_9222⟩ := hZ' j z hz
    exact ⟨t1, t2, aux_sym_9222.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j))⟩
  · obtain ⟨i, ⟨hi, hb⟩, hb'⟩ := hN E (x.1 ≫ φ.i) β hβ
    refine ⟨_, ⟨⟨i, hi⟩, rfl⟩, ⟨j (y i), fun i' => ?_⟩, fun β' hβ' aux_sym_5060 => ?_⟩
    · obtain ⟨G, hG, hG'⟩ := hb _ ⟨i', rfl⟩
      have := aux_sym_8526 _ _ _ _ i' (j (y i)) (by
        rw [mul_assoc, div_mul_cancel₀ _ (mul_ne_zero (pow_ne_zero _ (hj _))
          (pow_ne_zero _ (div_ne_zero_iff.1 (hunit i _ hi).1).1))]) hG' (hA ⟨i, hi⟩)
      refine ⟨G, hβ.mono _ _ hG, ?_⟩
      dsimp only
      rw [mul_assoc (A _), mul_pow (A _), mul_right_comm, this, mul_assoc]
    · obtain ⟨j', hj'⟩ := hb' _ _ φ.q β' hβ' aux_sym_5060 hq
      obtain ⟨z, hz, hz'⟩ := h_step_32611 j' β' _ _ hβ' hj' (aux_sym_600 ⟨i, hi⟩)
      refine ⟨z, Finset.mem_biUnion.2 ⟨j', Finset.mem_univ _, hz⟩, ?_⟩
      rw [← Finset.mul_prod_erase _ N' (Finset.mem_univ j'), ← mul_assoc]
      exact hβ'.mono _ _ hz'

end aux_sym_5167.AuxNs2369.AuxNs5212
