import Proofs.General.AuxDefs39

noncomputable section
namespace aux_sym_5167.AuxNs99
open CategoryTheory AlgebraicGeometry AuxNs2369

namespace NumberFieldLocalRingNs

theorem aux_decl_448 {L : Type} [Field L] {C : Subring L} {x y : L} (h : subringDef_37 C x) (h' : subringDef_37 C y) :
    subringDef_37 C (x / y) :=
  ⟨div_ne_zero h.1 h'.1, by rw [div_eq_mul_inv]; exact mul_mem h.2.1 h'.2.2,
    by rw [inv_div, div_eq_mul_inv]; exact mul_mem h'.2.1 h.2.2⟩

theorem aux_sym_104 (h : AuxStruct278) {m : ℕ} (σ : AuxNs86 m) : ∃ Φ : AuxStruct308, ∀ (F : Type) [Field F] (P : Pair F)
    (E : Type) [Field E] [NumberField E] [Algebra F E] (τ : P.AuxStruct11 E m),
    σ.AuxNs346 E {O : ValuationSubring τ.C.field | ∃ j, O.toSubring = aux_sym_5398 (τ.y j).aux_decl_415} →
      ∃ w, Φ.schemeNumberFieldFinrankDef Φ.s Φ.r Φ.k m P w := by
  obtain ⟨S⟩ := h.fld_2716 σ.K σ.L m σ.Q σ.d 16 σ.A
  have con : GeometricallyConnected S.π := h.fld_159 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨θ, c, l, hθ, aux_sym_7565, hc⟩ := h.fld_1631 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨Z, z, f, hz, aux_sym_4369, eqn, hf, supp⟩ := h.fld_1953 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num)
  obtain ⟨aux_sym_7363, n, n', s, r, aux_sym_1070⟩ := h.fld_2174 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) l
    (fun y => c y / f y) fun j hj b χ hχ y hy => by
      have := aux_decl_448 (hc j hj b χ hχ y hy) (hf j hj b χ hχ y hy)
      rwa [one_mul, div_div_div_comm, mul_div_assoc, ← map_div₀, div_div] at this
  refine ⟨⟨⟨⟨S.X.X, S.T.X, S.π, S.T.b, θ, hθ, c, aux_sym_7565⟩, Z, z, f, eqn⟩, n, n', s, r, 16, aux_sym_7363, by norm_num, aux_sym_1070⟩, ?_⟩
  rintro F _ P E _ _ _ τ ⟨φ⟩
  obtain ⟨t, i, sq, hi⟩ := h.fld_2420 σ.K σ.L m σ.Q σ.d 16 σ.A S σ.ne (by norm_num) σ.j σ.mem E τ.C _ f φ hf
  obtain ⟨u, hu, hu'⟩ := aux_sym_1070 ((τ.x.1 ≫ i) (IsLocalRing.closedPoint E))
  obtain ⟨a, ha⟩ := (AuxNs409.aux_sym_1114.fld_876 _ E _ (τ.x.1 ≫ i) s).1.2 ⟨_, hu⟩
  obtain ⟨b, hb⟩ := (AuxNs409.aux_sym_1114.fld_876 _ E _ (τ.x.1 ≫ i) r).1.2 ⟨_, hu'⟩
  refine ⟨_, E, _, inferInstance, _, τ, t, i, a, b, sq, ?_, ha, hb, rfl⟩
  obtain ⟨-, e, he⟩ := aux_lem_2201.aux_sym_9771 E τ.C
  rw [τ.divisor]
  refine Set.ext fun p => ((supp _).trans (hi p)).trans ⟨?_, ?_⟩
  · rintro ⟨O, ⟨j, hj⟩, hO⟩
    exact ⟨j, e.injective (Subtype.ext (ValuationSubring.toSubring_injective
      ((he _).1.trans (hj.symm.trans (hO.trans (he _).1.symm)))))⟩
  · rintro ⟨j, rfl⟩
    exact ⟨(e _).1, ⟨j, (he _).1⟩, (he _).1⟩

end NumberFieldLocalRingNs

theorem aux_lem_5891 (h : AuxStruct278) : AuxNs2369.AuxNs416 := by
  intro g m hyp
  obtain ⟨N, σ, hσ⟩ := h.aux_sym_7162 g m hyp
  choose Φ hΦ using fun i => NumberFieldLocalRingNs.aux_sym_104 h (σ i)
  refine ⟨N, Φ, fun F _ _ P hg hm => ?_⟩
  obtain ⟨M, _, _, _, y, e, inj, H⟩ := h.descend F P m hm
  obtain ⟨i, hi⟩ := hσ M y (e.trans hg) inj
  obtain ⟨E, _, _, _, τ, hτ⟩ := H _ hi
  exact ⟨i, hΦ i F P E τ hτ⟩

end aux_sym_5167.AuxNs99
