import Proofs.NumberField.NumberFieldMvpolyPoly135

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_2206.aux_sym_9640
open Matrix MvPolynomial NumberField aux_sym_6671.AuxNs6498 aux_sym_1752
open Subring (inclusion closure)
variable {D : AuxStruct54} {C : D.AuxNs171} {s : AuxNs38} {K : aux_sym_6424} {W : aux_sym_1752 D C s K} {y y' : aux_sym_3583 D.n ℝ} {a b : W.F} {S S' T : Subring W.F}
  {O : Subring ℂ} {M M' d p l N : ℕ} {α : aux_sym_5046 D.n ℚ} {i : Fin (C.r 3)} {j j' : Fin W.n} {σ : ℂ ≃+* ℂ} {u : ℕ → aux_sym_5046 D.n ℤ}
  {Ψ : W.F ≃+* W.F} {V : ValuationSubring ℂ} {v : aux_sym_360 p} {H : aux_sym_7836.AuxNs4060 s.N l}
open IsLocalRing
variable (A : W.AuxNs5052 H N) (P : W.AuxNs635 N v)
include A P
theorem aux_sym_425 [Fact p.Prime] (aux_sym_3403 : matrixRingHomDef_5) (cmp : auxDef_10406) (aux_sym_5310 : derivationRingHomDef_4) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_5928 : auxDef_10081) (aux_sym_5807 : AuxNs4880) {𝒢} (G : W.ringHomDef_64 N 𝒢) (L : AuxNs1460 M)
    (c : M.Coprime p) (j) : ∃ (ι : Type) (_ : Finite ι) (R : ι → Type) (_ : ∀ a, CommRing (R a)) (δ : ∀ a, W.AuxStruct249 v M (R a)),
      (∀ a, j = (δ a).j) ∧ ∀ (ε : W.S j →+* v.V) y, W.aux_sym_3628 y (aux_sym_5049 v ε) → ∃ a x, (δ a).aux_sym_6738 x y := by
  obtain ⟨S, r, le, -⟩ := aux_sym_5807 D C s K W l H N A p v P M j ∅ L c (by simp)
  obtain ⟨ι, _, Q, _, μ, q, f⟩ := aux_lem_7290 aux_sym_3403 cmp aux_sym_5310 aux_sym_9403 aux_sym_5928 (A.aux_sym_4369 j).1 r.aux_sym_4369 P.pr.1 v (fun _ _ φ => ∃ g, aux_sym_7961.AuxNs199 (W.P j) W.𝒬 φ g)
    (fun _ _ _ _ _ η ⟨_, h⟩ => ⟨_, aux_lem_110 h η⟩) fun k _ _ x => let ⟨a, _, φ, g, y, h, e⟩ := G.2.2 j k x; ⟨a.R, _, φ, y, h.aux_sym_4369.1, ⟨g, h.aux_sym_4369.2⟩, e⟩
  choose q g q' using q
  refine ⟨{a // ∃ (x : Q a →+* v.V) (y : _), W.aux_sym_3628 y ((aux_sym_5049 v x).comp (μ a))}, inferInstance, fun a => Q a, inferInstance,
    fun a => ⟨j, S, r, c, μ a, g a, q a, q' a, a.2⟩, fun _ => rfl, fun ε y h => ?_⟩
  have i : S ≤ W.aux_sym_5530 (W.S j ⊔ aux_sym_2745 W.F v.V.toSubring) := le.trans (sup_le (le_sup_left.trans aux_le_lem_7668) (inf_le_right.trans (aux_le_lem_8333 A.aux_le_lem_1309)))
  have aux_sym_2124 : W.S j ⊔ aux_sym_2745 W.F v.V.toSubring ≤ W.aux_sym_5849 y v.V.toSubring := sup_le (fun a m => (aux_iff_lem_1181 h.aux_sym_208).2 ⟨_, (ε ⟨a, m⟩).2, h ⟨a, m⟩⟩)
    (aux_le_lem_7038 fun c m => (aux_iff_lem_1181 h.aux_sym_208).2 ⟨_, m, A.aux_lem_23390 h.aux_sym_208 c⟩)
  obtain ⟨ε', t⟩ := ring_hom_exists_lem (S := S) v fun a m =>
    have e := aux_lem_15961 h.aux_sym_208 ⟨a, A.aux_le_lem_3901 h.aux_sym_208 h.le (aux_le_lem_8333 (sup_le_sup_left (aux_le_lem_7153 le_top) _) (i m))⟩
    ⟨_, e.int (fun s n => (aux_iff_lem_1181 h.aux_sym_208).1 (aux_sym_2124 n)) (i m), e⟩
  obtain ⟨a, x, rfl⟩ := f ε'
  exact ⟨⟨a, x, y, t⟩, x, t⟩
omit A P in
theorem aux_decl_74 (aux_sym_3403 : matrixRingHomDef_5) (cmp : auxDef_10406) (aux_sym_5310 : derivationRingHomDef_4) (push : auxDef_11580) (aux_sym_9403 : powerSeriesRingHomComplexDef) (aux_sym_5928 : auxDef_10081) (pt : AuxNs189) (aux_sym_5807 : AuxNs4880) : ringHomDef_24 := by
  refine fun D C s K W l H N A p _ v P => ⟨fun _ => ring_hom_exists_lem_3 A P, fun M j S h ε y R _ φ g x c t aux_sym_4369 is e => ?_, fun 𝒢 G M L c => ?_⟩
  · obtain ⟨Q, _, η, η', ζ, g1, e1, rfl, rfl, q⟩ := push _ R _ ((iff_of_ring_hom_lem_7 A aux_sym_3403 φ).2 aux_sym_4369) p _ _ _ φ _ _ x ε P.pr.1 h.aux_sym_4369 inferInstance (aux_sym_8811 v)
      (fun a m => by simpa using isUnit_one_sub_self_of_mem_nonunits _ (neg_mem m : -a ∈ maximalIdeal _)) e
    exact ⟨Q, _, ⟨j, S, h, c, η', _, e1 ▸ g1, e1 ▸ aux_lem_110 is η, ζ, y, t⟩, η, ζ, rfl, rfl, rfl, DFunLike.congr_fun e1, rfl, t, q⟩
  choose ι _ R _ δ e h using aux_sym_425 A P aux_sym_3403 cmp aux_sym_5310 aux_sym_9403 aux_sym_5928 aux_sym_5807 G L c
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin (Σ j, ι j)
  refine ⟨n, fun a => R _ (f.symm a).2, inferInstance, fun a => δ _ (f.symm a).2, fun y i => ?_, fun j k _ _ ξ z => ?_⟩
  · obtain ⟨j, ε, t⟩ := ring_hom_exists_lem_3 A P i
    obtain ⟨a, q⟩ := h j ε y t
    exact (f.symm.surjective.exists (p := fun a => ∃ x, (δ _ a.2).aux_sym_6738 x y)).1 ⟨⟨j, a⟩, q⟩
  choose φ aux_sym_4369 e1 e2 using fun a => aux_decl_26 A aux_sym_3403 (δ j a) (e j a)
  obtain ⟨E, hE⟩ := (aux_sym_5928 _ _ _ φ aux_sym_4369).2 (((maximalIdeal v.V).comap (aux_sym_9048 A v.V)).map (aux_sym_9174 A j)) fun 𝔪 m le => by
    obtain ⟨ε, y, t, rfl⟩ := aux_sym_27 A P aux_sym_3403 aux_sym_9403 pt 𝔪 (Ideal.map_le_iff_le_comap.1 le)
    obtain ⟨a, x, q⟩ := h j ε y t
    exact ⟨a, _, RingHom.ker_isPrime ((residue v.V).comp x), by rw [RingHom.comap_ker, eq_of_ring_hom_lem_317 t (e2 a x y q), RingHom.comp_assoc]⟩
  obtain ⟨a, -, x, rfl⟩ := hE k ξ ((Ideal.map_le_iff_le_comap (K := RingHom.ker ξ)).2 fun a m =>
    z _ a rfl ((v.V.valuation_lt_one_iff _).1 m))
  exact (f.symm.surjective.exists (p := fun c => ∃ (e : j = (δ _ c.2).j) (x' : R _ c.2 →+* k),
    ∀ b, x.comp (φ a) b = x' ((δ _ c.2).φ ⟨b.1, e ▸ b.2⟩))).1 ⟨⟨j, a⟩, e j a, x, fun b => congrArg x (e1 a b)⟩
end aux_sym_6671.aux_sym_2206.aux_sym_9640
