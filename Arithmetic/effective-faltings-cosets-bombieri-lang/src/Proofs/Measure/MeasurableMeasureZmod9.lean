module

public import Proofs.Measure.MeasurableMeasureZmod7

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace aux_sym_4249.AuxNs1028.AuxNs1506
open aux_sym_1256 (aux_sym_225 aux_sym_271)

theorem aux_lem_27706 {π : Type} [Fintype π] [DecidableEq π] (q : π → ℕ) [∀ p, NeZero (q p)] (hq : ∀ p, 2 ≤ q p)
    (idx : π ↪ ℕ) : AuxNs2909 fun ω p => aux_sym_271 (q p) (idx p) ω := by
  have h₁ : ∀ p, AuxNs2909 (aux_sym_271 (q p) (idx p)) := fun p =>
    (aux_sym_1256.aux_iff_lem_1763.1 (aux_sym_1256.aux_lem_25377 (hq p) (σ := Unit) ⟨fun _ => idx p, fun _ _ _ => rfl⟩)).1 ()
  refine aux_sym_1256.aux_iff_lem_1763.2 ⟨h₁, fun p => (h₁ p).1, fun c => ?_⟩
  have hinj : Function.Injective fun p => aux_sym_225 (q p) (idx p) := fun p p' h => idx.injective (congrArg Prod.snd h)
  have hind : iIndepFun (fun (n : aux_sym_247) (ω : aux_sym_1797) => ω n) aux_sym_7730 :=
    iIndepFun_infinitePi (X := fun _ x => x) fun _ => measurable_id
  have h := (hind.precomp hinj).measure_inter_preimage_eq_mul Finset.univ
    (sets := fun p => {a | ((a : ℕ) : ZMod (q p)) = c p}) fun _ _ => MeasurableSet.of_discrete
  simp only [aux_sym_297, measureReal_def, ← ENNReal.toReal_prod]
  refine congrArg ENNReal.toReal (Eq.trans (congrArg aux_sym_7730 ?_) h)
  ext ω
  simp [aux_sym_271]

theorem measure_eq_of_zmod_lem {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]
    {E : aux_sym_1797 → ∀ α, ZMod (q α)} (h : AuxNs2909 E) :
    aux_sym_7730.map (fun ω α => ((E ω α).val : ℤ)) = Measure.pi fun α => measureDef_15 (q α) := by
  have := fun α => aux_lem_26072 (u := q α) (by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne (q α)))
  have l : Loc fun ω α => ((E ω α).val : ℤ) := h.1.comp fun x α => ((x α).val : ℤ)
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), Measure.pi_singleton,
    ENNReal.toReal_prod, ← measureReal_def, map_measureReal_apply (measurable_lem_45 l) MeasurableSet.of_discrete]
  have hc : ∀ α, (Set.Ico (0 : ℤ) (q α)).ncard = q α := fun α => by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset]
    simp
  simp only [← measureReal_def, aux_eq_lem_12440 (Set.finite_Ico _ _), hc]
  by_cases aux_sym_7472 : ∀ α, c α ∈ Set.Ico (0 : ℤ) (q α)
  · have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = {ω | E ω = fun α => (c α : ZMod (q α))} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, funext_iff]
      refine forall_congr' fun α => ⟨fun h' => by rw [← h', Int.cast_natCast, ZMod.natCast_zmod_val], fun h' => ?_⟩
      rw [h', ZMod.val_intCast, Int.emod_eq_of_lt (aux_sym_7472 α).1 (aux_sym_7472 α).2]
    rw [e]
    refine (h.2 _).trans ?_
    simp [aux_sym_7472]
  · obtain ⟨α, hα⟩ := not_forall.1 aux_sym_7472
    have e : (fun ω α => ((E ω α).val : ℤ)) ⁻¹' {c} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun ω hω => hα ?_
      rw [← Set.mem_singleton_iff.1 hω]
      exact ⟨Nat.cast_nonneg _, Int.ofNat_lt.2 (ZMod.val_lt _)⟩
    rw [e, measureReal_empty, Finset.prod_eq_zero (Finset.mem_univ α) (by simp [hα])]

variable {κ σ ι : Type} [Fintype κ] [Fintype σ] [DecidableEq ι] (aux_sym_7739 : σ → ι) (c : κ → ι) {Q : κ → ℕ}

theorem aux_lem_5303 (hQ : ∀ b, 2 ≤ Q b) (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ F : aux_sym_1797 → σ → ℤ, Loc F ∧ (aux_sym_7730.map F = Measure.pi fun α => measureDef_15 (∏ b with c b = aux_sym_7739 α, Q b : ℕ)) ∧
      ∀ b α, aux_sym_7739 α = c b → ∀ ω ω' : aux_sym_1797, ω (aux_sym_225 (Q b) (idx (b, α))) = ω' (aux_sym_225 (Q b) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b] := by
  classical
  have e : ∀ α, ∏ b with c b = aux_sym_7739 α, Q b = ∏ b : {b // c b = aux_sym_7739 α}, Q b := fun α =>
    Finset.prod_subtype _ (by simp) _
  simp only [e]
  have : ∀ b, NeZero (Q b) := fun b => ⟨by have := hQ b; omega⟩
  have : ∀ α, NeZero (∏ b : {b // c b = aux_sym_7739 α}, Q b) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let aux_sym_1696 := fun α => ZMod.prodEquivPi (fun b : {b // c b = aux_sym_7739 α} => Q b) fun b b' h => hc (Subtype.coe_ne_coe.2 h)
  let aux_sym_10401 : (Σ α, {b // c b = aux_sym_7739 α}) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b, hb⟩ ⟨α', b', hb'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (aux_lem_27706 (fun p : Σ α, {b // c b = aux_sym_7739 α} => Q p.2) (fun p => hQ _) aux_sym_10401).comp (aux_sym_1256.aux_lem_18682
    ((Equiv.piCurry fun α (b : {b // c b = aux_sym_7739 α}) => ZMod (Q b)).trans
      (Equiv.piCongrRight fun α => (aux_sym_1696 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), measure_eq_of_zmod_lem hE, fun b α hb ω ω' h => ?_⟩
  have h_step_53226 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b)) = aux_sym_1696 α x ⟨b, hb.symm⟩ := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b : {b // c b = aux_sym_7739 α} => Q b) _ x ⟨b, hb.symm⟩).trans
      (ZMod.castHom_apply _)).symm
  have key : ∀ ω : aux_sym_1797, ((((aux_sym_1696 α).symm fun b => aux_sym_271 (Q b) (idx (b, α)) ω).val : ℤ) : ZMod (Q b)) =
      aux_sym_271 (Q b) (idx (b, α)) ω := fun ω => by
    have := congrFun ((aux_sym_1696 α).apply_symm_apply fun b => aux_sym_271 (Q b) (idx (b, α)) ω) ⟨b, hb.symm⟩
    exact (h_step_53226 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [aux_sym_271, h]

theorem aux_lem_7012 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b, 2 ≤ Q b)
    (hc : Pairwise fun b b' => Nat.Coprime (Q b) (Q b')) (idx : κ × σ ↪ ℕ) :
    ∃ g : aux_sym_4202, ∀ b α, aux_sym_7739 α = c b → ∀ h : aux_sym_4202,
      (∀ ω, (g⁻¹ * h * g : aux_sym_4202).1 ω (aux_sym_225 (Q b) (idx (b, α))) = ω (aux_sym_225 (Q b) (idx (b, α)))) →
      aux_sym_7730.real {ω | ¬ Z α ω ≡ aux_decl_574 h (Z α) ω [ZMOD Q b]} ≤
        2 * aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (∏ b with c b = aux_sym_7739 α, Q b : ℕ))
          (Measure.pi fun α => measureDef_15 (∏ b with c b = aux_sym_7739 α, Q b : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := aux_lem_5303 aux_sym_7739 c hQ hc idx
  have h_step_53872 : Loc fun ω α => Z α ω % (∏ b with c b = aux_sym_7739 α, Q b : ℕ) :=
    (aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (∏ b with c b = aux_sym_7739 α, Q b : ℕ)
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 lF h_step_53872
  rw [hF, eq_of_measure_lem_4] at hg
  refine ⟨g, fun b α hb h hh => ?_⟩
  set aux_sym_8494 : aux_sym_1797 → Prop := fun ω => aux_decl_574 g F ω ≠ fun α => Z α ω % (∏ b with c b = aux_sym_7739 α, Q b : ℕ) with h_step_21078
  have h_step_2261 : Loc aux_sym_8494 := ((lF.aux_decl_574 g).aux_sym_352 h_step_53872).comp fun v => v.1 ≠ v.2
  have h_step_52168 : ∀ ω, ¬ aux_sym_8494 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    refine (Int.mod_modEq _ _).of_dvd (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ ?_))
    simp [hb]
  have hsub : {ω | ¬ Z α ω ≡ aux_decl_574 h (Z α) ω [ZMOD Q b]} ⊆ {ω | aux_sym_8494 ω} ∪ {ω | aux_decl_574 h aux_sym_8494 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((h_step_52168 ω h₁).symm.trans ((hres b α hb _ _ ?_).trans (h_step_52168 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have aux_sym_4717 : aux_sym_7730.real {ω | aux_decl_574 h aux_sym_8494 ω} = aux_sym_7730.real {ω | aux_sym_8494 ω} := aux_sym_1256.aux_eq_lem_7317 h h_step_2261
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [aux_sym_4717, two_mul]
  exact add_le_add hg hg

end aux_sym_4249.AuxNs1028.AuxNs1506
