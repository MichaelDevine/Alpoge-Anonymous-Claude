module

public import Proofs.Measure.MeasurableMeasureRingHom

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace aux_sym_4249.AuxNs1028.AuxNs2206
open aux_sym_1256 (aux_sym_225 aux_sym_271)
open AuxNs1506

variable {κ σ : Type} [Fintype κ] [Fintype σ] {Q : κ → σ → ℕ}

theorem aux_lem_5303 (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ F : aux_sym_1797 → σ → ℤ, Loc F ∧
      (aux_sym_7730.map F = Measure.pi fun α => measureDef_15 (∏ b, Q b α : ℕ)) ∧
      ∀ b α, ∀ ω ω' : aux_sym_1797,
        ω (aux_sym_225 (Q b α) (idx (b, α))) = ω' (aux_sym_225 (Q b α) (idx (b, α))) →
        F ω α ≡ F ω' α [ZMOD Q b α] := by
  classical
  have : ∀ b α, NeZero (Q b α) := fun b α => ⟨by have := hQ b α; omega⟩
  have : ∀ α, NeZero (∏ b, Q b α) := fun _ =>
    ⟨Finset.prod_ne_zero_iff.2 fun _ _ => NeZero.ne _⟩
  let e : ∀ α, ZMod (∏ b, Q b α) ≃+* ∀ b, ZMod (Q b α) := fun α =>
    ZMod.prodEquivPi _ (hc α)
  let E : aux_sym_1797 → ∀ α, ZMod (∏ b, Q b α) := fun ω α =>
    (e α).symm fun b => aux_sym_271 (Q b α) (idx (b, α)) ω
  have hE : AuxNs2909 E := aux_sym_1256.aux_sym_1069.aux_lem_17925
    (aux_lem_27706 (π := κ × σ) _ (fun p => hQ p.1 p.2) idx)
    ⟨fun x α => (e α).symm fun b => x (b, α), fun c p => e p.2 (c p.2) p.1,
      fun x => by ext; simp, fun c => funext fun α => (e α).symm_apply_apply (c α)⟩
  refine ⟨fun ω α => ((E ω α).val : ℤ), hE.1.comp fun x α => ((x α).val : ℤ),
    measure_eq_of_zmod_lem hE, fun b α ω ω' hω => ?_⟩
  have hk : ∀ x : ZMod (∏ b, Q b α), ((x.val : ℤ) : ZMod (Q b α)) = e α x b := fun x => by
    have hd : Q b α ∣ ∏ b, Q b α := Finset.dvd_prod_of_mem _ (Finset.mem_univ b)
    rw [Int.cast_natCast, ZMod.natCast_val, ← ZMod.castHom_apply (h := hd)]
    exact congrArg (· x) (RingHom.ext_zmod _ ((Pi.evalRingHom _ b).comp (e α).toRingHom))
  rw [← ZMod.intCast_eq_intCast_iff, hk, hk]
  simp [E, aux_sym_271, hω]

theorem aux_lem_7012 {Z : σ → aux_sym_1797 → ℤ} (l : ∀ α, Loc (Z α)) (hQ : ∀ b α, 2 ≤ Q b α)
    (hc : ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α) (Q b' α)) (idx : κ × σ ↪ ℕ) :
    ∃ g : aux_sym_4202, ∀ b α, ∀ h : aux_sym_4202,
      (∀ ω, (g⁻¹ * h * g : aux_sym_4202).1 ω (aux_sym_225 (Q b α) (idx (b, α))) =
        ω (aux_sym_225 (Q b α) (idx (b, α)))) →
      aux_sym_7730.real {ω | ¬ Z α ω ≡ aux_decl_574 h (Z α) ω [ZMOD Q b α]} ≤
        2 * aux_sym_5955 (aux_sym_7730.map fun ω α => Z α ω % (∏ b, Q b α : ℕ))
          (Measure.pi fun α => measureDef_15 (∏ b, Q b α : ℕ)) := by
  classical
  obtain ⟨F, hF, h_step_25479, hres⟩ := aux_lem_5303 hQ hc idx
  let aux_sym_5085 : aux_sym_1797 → σ → ℤ := fun ω α => Z α ω % (∏ b, Q b α : ℕ)
  have h_step_42260 : Loc aux_sym_5085 := by
    choose I hI using l
    exact ⟨Finset.univ.biUnion I, fun x y hxy => funext fun α =>
      congrArg (· % _) (hI α fun i hi => hxy i (by simpa using ⟨α, hi⟩))⟩
  obtain ⟨g, hg⟩ := le_of_measurable_lem_5 hF h_step_42260
  refine ⟨g, fun b α h hh => ?_⟩
  let A := {ω | aux_decl_574 g F ω ≠ aux_sym_5085 ω}
  have hA : aux_sym_7730.real A ≤ aux_sym_5955 (aux_sym_7730.map aux_sym_5085) (Measure.pi fun α => measureDef_15 (∏ b, Q b α : ℕ)) := by
    rw [eq_of_measure_lem_4, ← h_step_25479]; exact hg
  have hpre : aux_sym_7730.real (h.1.symm ⁻¹' A) ≤ aux_sym_7730.real A := by
    refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
    have := Measure.le_map_apply (measurable_lem_42 h⁻¹).aemeasurable (μ := aux_sym_7730) A
    rwa [aux_eq_lem_6480] at this
  have hd : ((Q b α : ℕ) : ℤ) ∣ ((∏ b, Q b α : ℕ) : ℤ) :=
    Int.natCast_dvd_natCast.2 (Finset.dvd_prod_of_mem _ (Finset.mem_univ b))
  have hsub : {ω | ¬ Z α ω ≡ aux_decl_574 h (Z α) ω [ZMOD Q b α]} ⊆ A ∪ h.1.symm ⁻¹' A := by
    intro ω hω
    by_contra hn
    simp only [Set.mem_union, Set.mem_preimage, A, Set.mem_ofPred_eq, not_or, not_not] at hn
    have h1 := congrFun hn.1 α
    have h2 := congrFun hn.2 α
    refine hω (((Int.mod_modEq _ _).symm.of_dvd hd).trans ?_)
    simp only [aux_decl_574, Function.comp_apply, aux_sym_5085] at h1 h2 ⊢
    rw [← h1]
    have hn' := hh (g.1.symm (h.1.symm ω))
    simp [Subgroup.coe_mul, Equiv.Perm.mul_apply, Equiv.Perm.inv_def] at hn'
    exact (hres b α _ _ hn').trans (h2 ▸ (Int.mod_modEq _ _).of_dvd hd)
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (by linarith))

theorem mem_of_coprime_eventually_lem {R : AuxNs6363} {Z : σ → auxDef_6683} (l : ∀ α i, Loc (Z α i))
    (Q : κ → σ → ℕ → ℕ)
    (hQ : ∀ᶠ i in (R.U : Filter ℕ), (∀ b α, 2 ≤ Q b α i) ∧
      ∀ α, Pairwise fun b b' => Nat.Coprime (Q b α i) (Q b' α i))
    (hu : R.measureDef_13 Z fun α i => ∏ b, Q b α i) :
    ∃ H : κ → Set aux_sym_7646, AuxNs6363.AuxNs4920 H ∧
      ∀ b, ∀ g ∈ H b, ∀ α, R.aux_decl_141 (Q b α) (Z α) (g • Z α) := by
  classical
  let idx : κ × σ ↪ ℕ := (Fintype.equivFin _).toEmbedding.trans Fin.valEmbedding
  have := fun i => aux_lem_7012 (Q := fun b α => Q b α i) (fun α => l α i)
  choose! g hg using fun i (hi : _ ∧ _) => this i hi.1 hi.2 idx
  let I : κ → ℕ → Finset aux_sym_247 := fun b i =>
    Finset.univ.image fun α => aux_sym_225 (Q b α i) (idx (b, α))
  refine ⟨fun b => {h | ∀ i ω, ∀ m ∈ I b i, ((g i)⁻¹ * h i * g i : aux_sym_4202).1 ω m = ω m},
    ⟨g, I, fun i b b' hb => ?_, fun _ => rfl⟩, fun b h hh α => ?_⟩
  · simp only [I, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    rintro _ ⟨α, rfl⟩ α' he
    exact hb (congrArg Prod.fst (idx.injective (congrArg Prod.snd he))).symm
  · refine (hu.aux_lem_188 2).mono' (.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hQ] with i hi
    exact hg i hi b α (h i) fun ω => hh i ω _ (by simp [I])

end aux_sym_4249.AuxNs1028.AuxNs2206
