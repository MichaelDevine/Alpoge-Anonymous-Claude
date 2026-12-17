import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleMem
import Proofs.Valuation.ValuationDerivationMatrixEq4
import Proofs.Valuation.ValuationSubmoduleAlgHom2
import Proofs.Valuation.ValuationMatrixSubmoduleEq

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585

open Module AuxNs6291 IntermediateField AuxNs36
open scoped NNReal Classical Matrix

theorem eq_of_submodule_lem_22 {F W : Type} [Field F] [AddCommGroup W] [Module F W] {V : ValuationSubring F} {S S' : Set W} {a : F}
    (h : Submodule.span V S = aux_sym_251 V a S') (c : F) : aux_sym_251 V c S = aux_sym_251 V (c * a) S' :=
  le_antisymm (aux_sym_2810 fun _ hs => mem_of_submodule_lem_21 c (fun _ h => aux_sym_1381 _ h) (h ▸ Submodule.subset_span hs))
    (aux_sym_2810 fun s hs => mul_smul c a s ▸ mem_of_submodule_lem_11 c (fun _ h => aux_sym_1381 _ h) (h ▸ aux_sym_1381 a hs))

theorem aux_mem_lem_1316 {F : Type} [Field F] {V : ValuationSubring F} {a : F} {n : ℕ} (hn : 0 < n) (h : a ^ n ∈ V) :
    a ∈ V := by
  rwa [← V.valuation_le_one_iff, map_pow, pow_le_one_iff_of_nonneg zero_le hn.ne', V.valuation_le_one_iff] at h

section

variable {Ω K : Type} [Field Ω] [Field K] [Algebra Ω K] {ρ N : ℕ} {V : ValuationSubring K} {κ : Fin ρ → Ω}
  {E G G' : Set (aux_sym_5458 K ρ)} {Λ : Set (K × K)} {p l : aux_sym_5458 K ρ} {u x z m a θ : K}
  (h : Loc V N κ E G G' Λ p l u (x ^ N) z m) (hN : 0 < N) (hu : u ≠ 0) (hx : x ≠ 0) (ha : a ≠ 0)
include h hN hu hx ha

theorem Loc.low : aux_sym_251 V a E ⊔ aux_sym_251 V (a / (u * x)) G' = aux_sym_251 V a (insert (x⁻¹ • p) E) := by
  have e : ∀ y ∈ aux_sym_251 V (u * x ^ N) E, (a / (u * x)) • y ∈ aux_sym_251 V a E := fun y =>
    mem_of_submodule_lem_21 _ fun s => aux_mem_lem_2274 ha <| by
      obtain ⟨N, rfl⟩ := Nat.exists_eq_add_one.2 hN
      convert pow_mem (aux_mem_lem_1316 hN h.aux_sym_6817) N using 1
      field_simp
      ring
  have e' : a • x⁻¹ • p = (a / (u * x) * u) • p := by
    rw [smul_smul]
    congr 1
    field_simp
  refine le_antisymm (sup_le (aux_lem_29261 (Set.subset_insert _ _)) (aux_sym_2810 fun v aux_sym_6589 => ?_)) (aux_sym_2810 ?_)
  · obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (h.sub v aux_sym_6589)
    rw [smul_add]
    refine add_mem (mem_of_submodule_lem_21 _ ?_ hy) (aux_lem_29261 (Set.subset_insert _ _) (e _ hy'))
    rintro _ rfl
    exact e' ▸ aux_sym_1381 a (Set.mem_insert _ _)
  · rintro _ (rfl | hs)
    · obtain ⟨y, hy, y', hy', e1⟩ := Submodule.mem_sup.1 h.gen
      rw [e', mul_smul, ← e1, smul_add, add_comm]
      exact Submodule.add_mem_sup (e _ hy') (mem_of_submodule_lem_11 _ (fun _ => aux_sym_1381 _) hy)
    · exact Submodule.mem_sup_left (aux_sym_1381 a hs)

theorem Loc.high (hθ : θ ≠ 0) (h1 : ∀ g ∈ G, g.2 / (u * θ * x ^ N) ∈ V)
    (h2 : ∃ g ∈ G, g.2 ≠ 0 ∧ u * θ * x ^ N / g.2 ∈ V) : aux_sym_251 V a (insert (x⁻¹ • p) E) ⊔ aux_sym_251 V (a / (u * x ^ N / x)) G =
      aux_sym_251 V a (insert ((θ * x) • l) (insert (x⁻¹ • p) E)) := by
  have key : ∀ g ∈ G, (a / (u * x ^ N / x)) • (g - g.2 • l) ∈ aux_sym_251 V a (insert (x⁻¹ • p) E) := fun g hg => by
    refine mem_of_submodule_lem_21 _ ?_ (h.sec g hg)
    rintro _ (rfl | hs)
    · have : z * x ^ 2 ∈ V := aux_mem_lem_1316 hN (by convert h.aux_sym_5578 using 1; ring)
      convert aux_lem_24988 this (aux_sym_1381 a (Set.mem_insert (x⁻¹ • p) E)) using 1
      simp only [smul_smul]
      congr 1
      field_simp
    · exact aux_mem_lem_2274 ha (by convert aux_mem_lem_1316 hN h.aux_sym_6817 using 1; field_simp) (Or.inr hs)
  refine le_antisymm (sup_le (aux_lem_29261 (Set.subset_insert _ _)) (aux_sym_2810 fun g hg => ?_)) (aux_sym_2810 ?_)
  · rw [← sub_add_cancel g (g.2 • l), smul_add]
    refine add_mem (aux_lem_29261 (Set.subset_insert _ _) (key g hg)) ?_
    convert aux_lem_24988 (h1 g hg) (aux_sym_1381 a (Set.mem_insert ((θ * x) • l) _)) using 1
    simp only [smul_smul]
    congr 1
    field_simp
  · rintro _ (rfl | hs)
    · obtain ⟨g, hg, aux_sym_6713, g1⟩ := h2
      convert aux_lem_24988 g1 (Submodule.add_mem_sup (neg_mem (key g hg)) (aux_sym_1381 (a / (u * x ^ N / x)) hg)) using 1
      rw [smul_sub, neg_sub, sub_add_cancel]
      simp only [smul_smul]
      congr 1
      field_simp
    · exact Submodule.mem_sup_left (aux_sym_1381 a hs)

end

open AuxNs18.AuxNs4457 AuxNs4727 in
theorem aux_sym_3126 : auxDef_2368 := by
  intro o hR hS L Ω K _ _ _ _ _ t x₀ hb hK A A' hA r κ ν P G G' Ψ N D aux_sym_9593 aux_sym_4950 Q h aux_sym_1323 aux_sym_1492
  have := hK.closed
  have ht : ∀ c : L, t - algebraMap L Ω c ≠ 0 := fun c e => by
    have := hA.aux_sym_6637
    rw [sub_eq_zero.1 e, show algebraMap Ω K (algebraMap L Ω c) = aux_sym_2745 Ω c from rfl, hA.const] at this
    exact zero_ne_one this
  have t0 : t ≠ 0 := by simpa using ht 0
  obtain ⟨r1, r2, aux_sym_1252, aux_sym_8663⟩ := hR K
  obtain ⟨k, hk⟩ := o.aux_sym_3262.fld_2839 L Ω t hb _ ν ⊤ h.fld_761
  obtain ⟨Y, hY⟩ := hk k le_rfl
  obtain ⟨Z, aux_sym_5944⟩ := h.fld_1326
  set D₁ := D - aux_sym_4950 + Q + (k : ℚ) • aux_sym_347 K t with h_step_41229
  obtain ⟨H', h_step_47210⟩ := hS K _ (Y.image (up K)) G' D₁ ((k : ℚ) • aux_sym_347 K t) (D + -aux_sym_4950) (by simpa [h_step_41229] using aux_sym_1492)
    (by convert r2 _ _ aux_sym_1323 (aux_sym_1252 k (aux_sym_347 K t) (by positivity) (r1 _ _)) using 1; rw [h_step_41229]; abel)
  obtain ⟨R, s1, s2⟩ := aux_sym_8663 (D + (N : ℚ) • -aux_sym_4950 - -aux_sym_4950 - D₁)
  obtain ⟨H, hH⟩ := hS K _ H' G (D₁ + R) D₁ (D + (N : ℚ) • -aux_sym_4950 - -aux_sym_4950) (by simpa using s1)
    (by convert s2 using 1; abel)
  have key : ∀ b V, AuxNs6225.AuxNs1608 b.1 V → ∃ θ x p, ∃ l : aux_sym_5458 K r, AuxStruct27 aux_sym_9593 V θ ∧ AuxStruct27 (-aux_sym_4950) V x ∧ x ∈ V ∧ ν b p ≤ 1 ∧
      (∃ c : Ω, ∃ p₀ ∈ P, p = c • p₀) ∧ l.2 = 1 ∧
      (∀ a, AuxStruct27 D₁ V a → aux_sym_5846 H' V = aux_sym_251 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
      ∀ a, AuxStruct27 (D₁ + R) V a → aux_sym_5846 H V = aux_sym_251 V a (insert ((θ * x) • l) (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1}))) ∧
        ∀ g ∈ H, aux_sym_7793 κ g ∈ aux_sym_251 V a (aux_decl_102 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c))) := by
    intro b V hV
    obtain ⟨u, θ, x, z, m, p, l, aux_sym_9835, aux_sym_2703, aux_sym_5889, hp, hp', top, hl⟩ := h.loc b V hV
    obtain ⟨-, g1, g2, -⟩ := o.gen K V
    obtain ⟨h_step_6580, -, -, h_step_23458⟩ := alg_hom_ne_zero_lem_2 o.gen t0 b V ((o.aux_sym_3262.under L Ω t hb K V).2 b hV) k
    have u0 := aux_ne_zero_lem_173 aux_sym_9835
    have x0 := aux_ne_zero_lem_173 aux_sym_5889
    have xV := aux_mem_lem_1316 h.pos hl.aux_sym_6817
    have low : ∀ a, AuxStruct27 D₁ V a → aux_sym_5846 H' V = aux_sym_251 V a (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})) := fun a ga => by
      rw [h_step_47210 V a _ _ ga ((g2 _ _ k).1 h_step_6580) (aux_lem_27920 aux_sym_9835 aux_sym_5889), ← hl.low h.pos u0 x0 (aux_ne_zero_lem_173 ga), Finset.coe_image]
      congr 1
      refine le_antisymm (aux_sym_2810 ?_) (aux_sym_2810 ?_)
      · rintro _ ⟨q, hq, rfl⟩
        rw [← alg_hom_eq_lem_305 t0 b k, div_mul_cancel₀ _ (pow_ne_zero _ h_step_23458)]
        exact aux_sym_1381 a ⟨_, le_of_submodule_lem_45 h.fld_761 b ((hY b).1 q hq).2, rfl⟩
      · rintro _ ⟨e, he, rfl⟩
        obtain ⟨c, hc, e1⟩ := (hY b).2 _ trivial (aux_lem_27781 h.fld_761 b k he)
        rw [show a • up K e = (a / algebraMap Ω K (AuxNs4457.aux_sym_308 b) ^ k) • up K (AuxNs4457.aux_sym_308 b ^ k • e) by
          rw [aux_sym_7291, smul_smul, map_pow, div_mul_cancel₀ _ (pow_ne_zero k h_step_23458)], e1, sum_eq_lem_739, Finset.smul_sum]
        exact sum_mem fun q hq => by
          rw [smul_comm]
          exact aux_lem_24988 (hV _ (hc q)) (aux_sym_1381 _ (Set.mem_image_of_mem _ hq))
    refine ⟨θ, x, p, l, aux_sym_2703, aux_sym_5889, xV, hp, hp', hl.one, low, fun a ga => ?_⟩
    obtain ⟨a', aux_sym_4305⟩ := aux_lem_7490 D₁ V
    have a0 := aux_ne_zero_lem_173 ga
    have n0 : u * θ * x ^ N ≠ 0 := mul_ne_zero (mul_ne_zero u0 (aux_ne_zero_lem_173 aux_sym_2703)) (pow_ne_zero _ x0)
    have e1 := hH V a a' _ ga aux_sym_4305 ((g1 _ _ (aux_lem_27920 aux_sym_9835 ((g2 _ _ N).1 aux_sym_5889))).2.2.2 _ _ aux_sym_5889).2
    rw [eq_of_submodule_lem_22 (low a' aux_sym_4305), div_mul_cancel₀ _ (aux_ne_zero_lem_173 aux_sym_4305)] at e1
    refine ⟨e1.trans (hl.high h.pos u0 x0 a0 (aux_ne_zero_lem_173 aux_sym_2703) (fun g hg => (aux_lem_474 V n0).1
      (top ▸ Finset.le_sup (f := fun g : aux_sym_5458 K r => V.valuation g.2) hg)) ?_), fun g hg => ?_⟩
    · obtain ⟨g, hg, e⟩ := G.exists_mem_eq_sup (Finset.nonempty_iff_ne_empty.2 fun e => n0 <| by
        rw [e, Finset.sup_empty, bot_eq_zero] at top
        exact (map_eq_zero _).1 top.symm) fun g => V.valuation g.2
      have aux_sym_6713 : g.2 ≠ 0 := fun e' => n0 ((map_eq_zero V.valuation).1 (by rw [← top, e, e', map_zero]))
      exact ⟨g, hg, aux_sym_6713, (aux_lem_474 V aux_sym_6713).1 (top.symm.trans e).le⟩
    have sub : aux_decl_102 A A' '' Ψ ⊆ aux_decl_102 A A' '' ↑(Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c)) :=
      Set.image_mono (by simp)
    obtain ⟨y, hy, y', hy', rfl⟩ := Submodule.mem_sup.1 (e1.le (Submodule.subset_span hg))
    rw [← aux_eq_lem_9958, map_add]
    refine add_mem (mem_of_submodule_linear_map_lem_17 _ ?_ hy) (mem_of_submodule_linear_map_lem_17 _ (fun g hg => mem_of_submodule_lem_21 _ (fun s hs => aux_mem_lem_2274 a0 ?_ (sub hs))
      (hl.log g hg)) hy')
    · rintro _ (rfl | ⟨e, he, rfl⟩)
      · rw [map_smul, smul_smul]
        refine mem_of_submodule_lem_21 _ (fun s hs => aux_mem_lem_2274 a0 (aux_mem_lem_1316 h.pos ?_) (sub hs)) hl.aux_sym_5854
        convert hl.mm using 1
        rw [← div_pow]
        congr 1
        field_simp
      · obtain ⟨c, hc, e2⟩ := aux_sym_5944 b
        have := alg_hom_eq_of_derivation_lem_18 hA c (ht c) one_ne_zero 0 κ a0 a e
        rw [← map_smul, aux_eq_lem_9958, this]
        refine aux_lem_24988 (by simpa [a0] using hV _ (e2 e he)) ?_
        rw [pow_zero, mul_one]
        exact aux_sym_1381 a ⟨_, Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc), rfl⟩
    · convert xV using 1
      field_simp
  refine ⟨H, H', D₁ + R, k, ⟨h.fld_761, fun b V hV => ?_, h.flat,
    Ψ ∪ Z.image fun c => algebraMap Ω K (t - algebraMap L Ω c), fun V hV a ga g hg => ?_⟩, fun V hV a a' ga aux_sym_4305 w => ?_⟩
  · obtain ⟨θ, x, p, l, aux_sym_2703, aux_sym_5889, xV, hp, hp', l1, -, e⟩ := key b V hV
    obtain ⟨a, ga⟩ := aux_lem_7490 (D₁ + R) V
    refine ⟨a, θ, x, ga, aux_sym_2703, aux_sym_5889, xV, p, hp, hp', (a * θ * x) • l.1, (e a ga).1.trans ?_⟩
    rw [aux_sym_251, Set.image_insert_eq, Set.image_insert_eq, Set.image_image, Set.union_insert, Set.union_singleton,
      Set.insert_comm, smul_smul, smul_smul, div_eq_mul_inv, ← mul_assoc]
    congr 3
    exact Prod.ext rfl (by simp [l1])
  · obtain ⟨b, hV⟩ := (o.aux_sym_3262.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, -, -, -, -, -, -, -, e⟩ := key b V hV
    have := (e a ga).2 g hg
    rwa [aux_sym_251, Set.image_image] at this
  · obtain ⟨b, hV⟩ := (o.aux_sym_3262.under L Ω t hb K V).1.1 hV
    obtain ⟨θ, x, p, l, aux_sym_2703, aux_sym_5889, -, -, -, l1, e', e⟩ := key b V hV
    have z : ∀ y ∈ Submodule.span V (insert (x⁻¹ • up K p) (up K '' {v | ν b v ≤ 1})), y.2 = 0 := fun y hy =>
      aux_mem_lem_1601 (LinearMap.snd K _ _) (U := ⊥) (by rintro _ (rfl | ⟨e, -, rfl⟩) <;> simp [up]) hy
    rw [e' a' aux_sym_4305, (e a ga).1, aux_sym_251, aux_sym_251, AuxStruct286.submodule_iff_lem_15 (aux_ne_zero_lem_173 aux_sym_4305), AuxStruct286.submodule_iff_lem_15 (aux_ne_zero_lem_173 ga),
      inv_smul_smul₀ (aux_ne_zero_lem_173 aux_sym_4305), inv_smul_smul₀ (aux_ne_zero_lem_173 ga)]
    refine ⟨fun hw => ⟨z w hw, Submodule.span_mono (Set.subset_insert _ _) hw⟩, fun ⟨h0, hw⟩ => ?_⟩
    obtain ⟨c, y, hy, rfl⟩ := Submodule.mem_span_insert.1 hw
    have : (c : K) = 0 := by simpa [aux_eq_lem_15398, z y hy, l1, aux_ne_zero_lem_173 aux_sym_2703, aux_ne_zero_lem_173 aux_sym_5889] using h0
    rwa [aux_eq_lem_15398, this, zero_smul, zero_add]

end aux_sym_5167.AuxNs6225.AuxNs18.aux_sym_4585
