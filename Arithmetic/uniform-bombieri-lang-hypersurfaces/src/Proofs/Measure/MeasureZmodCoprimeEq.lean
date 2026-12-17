module

public import Proofs.Measure.MeasurableMeasureZmod9

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace aux_sym_4249.AuxNs1028.AuxNs2206
open aux_sym_1256 (aux_sym_225 aux_sym_271)
open AuxNs1506

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem aux_lem_5303 (hQ : ∀ b α, 2 ≤ Q b α) (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α))
    (idx : κ × σ ↪ ℕ) :
    ∃ F : aux_sym_1797 → σ → ℤ, Loc F ∧ (aux_sym_7730.map F = Measure.pi fun α => measureDef_15 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : aux_sym_1797, ω (aux_sym_225 (Q b α) (idx (b, α))) = ω' (aux_sym_225 (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun α => ⟨Finset.prod_ne_zero_iff.2 fun b _ => NeZero.ne _⟩
  let aux_sym_1696 := fun α => ZMod.prodEquivPi (fun b => Q b α) (hc α)
  let aux_sym_10401 : (Σ _ : σ, κ) ↪ ℕ := ⟨fun p => idx (p.2, p.1), by
    rintro ⟨α, b⟩ ⟨α', b'⟩ h
    obtain ⟨rfl, rfl⟩ : b = b' ∧ α = α' := Prod.ext_iff.1 (idx.injective h)
    rfl⟩
  have hE := (aux_lem_27706 (fun p : Σ _ : σ, κ => Q p.2 p.1) (fun p => hQ _ _) aux_sym_10401).comp (aux_sym_1256.aux_lem_18682
    ((Equiv.piCurry fun α (b : κ) => ZMod (Q b α)).trans (Equiv.piCongrRight fun α => (aux_sym_1696 α).symm.toEquiv)))
  refine ⟨_, hE.1.comp fun x α => ((x α).val : ℤ), measure_eq_of_zmod_lem hE, fun b α ω ω' h => ?_⟩
  have h_step_53226 : ∀ x, (((ZMod.val x : ℕ) : ℤ) : ZMod (Q b α)) = aux_sym_1696 α x b := fun x => by
    rw [Int.cast_natCast, ZMod.natCast_val]
    exact ((ZMod.prodEquivPi_apply (fun b => Q b α) _ x b).trans (ZMod.castHom_apply _)).symm
  have key : ∀ ω : aux_sym_1797, ((((aux_sym_1696 α).symm fun b => aux_sym_271 (Q b α) (idx (b, α)) ω).val : ℤ) : ZMod (Q b α)) =
      aux_sym_271 (Q b α) (idx (b, α)) ω := fun ω => by
    have := congrFun ((aux_sym_1696 α).apply_symm_apply fun b => aux_sym_271 (Q b α) (idx (b, α)) ω) b
    exact (h_step_53226 _).trans this
  refine (ZMod.intCast_eq_intCast_iff _ _ _).1 ((key ω).trans (Eq.trans ?_ (key ω').symm))
  simp only [aux_sym_271, h]

theorem aux_lem_7012 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : aux_sym_4202, ∀ b α, ∀ h : aux_sym_4202,
      (∀ ω, (g⁻¹ * h * g : aux_sym_4202).1 ω (aux_sym_225 (Q b α) (idx (b, α))) = ω (aux_sym_225 (Q b α) (idx (b, α)))) →
      aux_sym_7730.real {ω | ¬ Z α ω ≡ aux_decl_574 h (Z α) ω [ZMOD Q b α]} ≤
        2 * aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (∏ b, Q b α : ℕ)) (Measure.pi fun α => measureDef_15 (∏ b, Q b α : ℕ)) := by
  obtain ⟨F, lF, hF, hres⟩ := aux_lem_5303 hQ hc idx
  have h_step_53872 : Loc fun ω α => Z α ω % (∏ b, Q b α : ℕ) := (aux_sym_1256.Loc.aux_decl_151 l).comp fun x α => x α % (∏ b, Q b α : ℕ)
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 lF h_step_53872
  rw [hF, eq_of_measure_lem_4] at hg
  refine ⟨g, fun b α h hh => ?_⟩
  set aux_sym_8494 : aux_sym_1797 → Prop := fun ω => aux_decl_574 g F ω ≠ fun α => Z α ω % (∏ b, Q b α : ℕ) with h_step_21078
  have h_step_2261 : Loc aux_sym_8494 := ((lF.aux_decl_574 g).aux_sym_352 h_step_53872).comp fun v => v.1 ≠ v.2
  have h_step_52168 : ∀ ω, ¬ aux_sym_8494 ω → F (g.1.symm ω) α ≡ Z α ω [ZMOD Q b α] := fun ω hω => by
    rw [show F (g.1.symm ω) α = _ from congrFun (not_not.1 hω) α]
    exact (Int.mod_modEq _ _).of_dvd
      (Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem (fun b => Q b α) (Finset.mem_univ b)))
  have hsub : {ω | ¬ Z α ω ≡ aux_decl_574 h (Z α) ω [ZMOD Q b α]} ⊆ {ω | aux_sym_8494 ω} ∪ {ω | aux_decl_574 h aux_sym_8494 ω} := fun ω hω => by
    by_contra hcon
    obtain ⟨h₁, h₂⟩ := not_or.1 hcon
    refine hω ((h_step_52168 ω h₁).symm.trans ((hres b α _ _ ?_).trans (h_step_52168 _ h₂)))
    rw [← hh (g.1.symm (h.1.symm ω))]
    simp [Equiv.Perm.inv_def]
  have aux_sym_4717 : aux_sym_7730.real {ω | aux_decl_574 h aux_sym_8494 ω} = aux_sym_7730.real {ω | aux_sym_8494 ω} := aux_sym_1256.aux_eq_lem_7317 h h_step_2261
  refine (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans ?_)
  rw [aux_sym_4717, two_mul]
  exact add_le_add hg hg

theorem mem_of_coprime_eventually_lem {R : AuxNs6363} {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i)) (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.measureDef_13 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧ ∀ b, ∀ g ∈ H b, ∀ α, R.aux_decl_141 (Q b α) (Z α) (g • Z α) := by
  classical
  obtain ⟨idx⟩ := nonempty_embedding_nat (κ × σ)
  let I : κ → ℕ → Finset aux_sym_247 := fun b i => Finset.univ.image fun α => aux_sym_225 (Q b α i) (idx (b, α))
  choose! g hg using fun i (hi : (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i)) =>
    aux_lem_7012 (Q := fun b α => Q b α i) (fun α => l α i) hi.1 hi.2 idx
  refine ⟨_, ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · refine Finset.disjoint_left.2 fun m hm hm' => ?_
    obtain ⟨α, -, rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨α', -, e⟩ := Finset.mem_image.1 hm'
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd e))).symm
  · refine (AuxNs6363.AuxNs803.aux_lem_188 hu 2).mono' (Eventually.of_forall fun _ => measureReal_nonneg)
      (hQ.mono fun i hi => ?_)
    exact hg i hi b α (h i) fun ω => hh i ω _ (Finset.mem_image_of_mem _ (Finset.mem_univ α))

end aux_sym_4249.AuxNs1028.AuxNs2206
