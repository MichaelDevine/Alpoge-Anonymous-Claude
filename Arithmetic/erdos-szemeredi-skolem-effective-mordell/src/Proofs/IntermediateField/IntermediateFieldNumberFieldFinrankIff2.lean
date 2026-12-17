import Proofs.General.AuxLemmas146
import Proofs.Scheme.SchemeIntermediateFieldNumberField37

noncomputable section
namespace aux_sym_5167.aux_sym_6953.aux_sym_8254
open NumberField AuxNs4886 Module aux_sym_5167.aux_sym_6953.Dual AuxNs4104 aux_sym_5167.AuxNs2305 aux_sym_5167.AuxNs2305.AuxNs3063 aux_sym_5167.AuxNs2305.AuxNs1936

theorem iff_of_intermediate_field_number_field_lem {L : IntermediateField ℚ (AlgebraicClosure ℚ)} [NumberField L] {A : AuxNs6036 L} {g : ℕ}
    (hg : A.dim = g) (m : AuxNs1953 L A.auxDef_212 g) (hm : m.AuxNs315) {𝒢 𝒩 : AuxNs4412 A (𝓞 L)}
    (h : auxDef_7089 𝒢) (hN : 𝒩.schemeAlgHomDef_3 ∨ 𝒩 = 𝒢) (H : ℝ) :
    auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L A.auxDef_212)) H ↔ auxDef_326 m H := by
  subst hg
  obtain hN | rfl := hN
  swap
  · exact aux_lem_6601 L A m 𝒩 hm (.inl h) H
  obtain ⟨F, _, _, ψ, hψ, aux_sym_5928, bound⟩ := aux_lem_24508 L A m hm
  have : IsLocalization (⊥ : Submonoid (𝓞 L)) (𝓞 L) := IsLocalization.self bot_le
  obtain ⟨B, -⟩ := AuxNs1508.aux_eq_lem_11632 _ m.isTranscendenceBasis.1
    (IntermediateField.isAlgebraic_adjoin_iff_top.2 m.isTranscendenceBasis.isAlgebraic)
  have rank : finrank A.auxDef_212 Ω[A.auxDef_212⁄L] = A.dim := by
    rw [finrank_eq_card_basis B, Fintype.card_fin]
  rw [AuxNs2522.aux_sym_6453 L (𝓞 L) ⊥ A 𝒩 (.inl hN) _ rank]
  have ne := aux_sym_10266 L _ F _ ψ hψ _ m aux_sym_5928
  refine ⟨aux_lem_32628 _ L _ m _ H (aux_sym_2119 L _ F _ ψ hψ _ m aux_sym_5928) ne subset_rfl, fun st => ?_⟩
  let 𝔞 : Submodule (𝓞 L) L :=
    { carrier := smoothMultipliers_2 L (𝓞 L) (m.kaehlerAlgHomCoeffDef L A.auxDef_212)
      zero_mem' := fun _ _ _ => by rw [map_zero, zero_smul]; exact AuxNs1097.aux_lem_26445 _
      add_mem' := fun ha hb O s r => by
        rw [map_add, add_smul]; exact AuxNs1097.aux_lem_3403 (ha O s r) (hb O s r)
      smul_mem' := fun r c hc O s hR => by
        rw [Algebra.smul_def, map_mul, mul_smul]
        exact AuxNs1097.aux_lem_4640 (fun _ hx _ hy => O.mul_mem hx hy) (hR r) (hc O s hR) }
  refine aux_sym_4346 L _ F _ ψ hψ _ m 𝔞 H ((Submodule.ne_bot_iff _).2 ne)
    (fun c hc => bound 𝒢 (.inl h) c fun z => ?_) st
  obtain ⟨O, hO, e, hR⟩ := aux_lem_32367 L (𝓞 L) ⊥ A 𝒢 z
  rw [e]
  exact aux_lem_2021 L _ _ O _ rank hO fun O' h_step_27837 le => hc O' h_step_27837 fun r => le (hR r)

theorem aux_lem_5636 (q : numberFieldDef_2) : intermediateFieldNumberFieldRingHomDef_2 := by
  intro K L _ _ A m b A' _ hm hC 𝒢 𝒩 hG hN
  let _ : Algebra K L := b.toAlgebra
  have : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq' (RingHom.ext_rat _ _)
  have : FiniteDimensional K L := Module.Finite.of_restrictScalars_finite ℚ K L
  obtain ⟨-, m₀, hm₀, -⟩ := aux_lem_21381 L A'
  obtain ⟨F, _, _, ψ, hψ, -⟩ := aux_lem_24508 L A' m₀ hm₀
  set φ := algebraMap A.auxDef_212 A'.auxDef_212 with hφ
  have low := aux_sym_512 K _ F _ _ (AuxNs4712.of_ring_hom_lem_71 hC hψ) _ m.coeff fun j => m.coord j
  have high := aux_sym_512 L _ F _ ψ hψ _ (φ m.coeff) fun j => φ (m.coord j)
  obtain ⟨aux_sym_9925, h_step_42480⟩ := (aux_sym_6498 K _ _).1 m
  have bL := high.1.2 (low.1.1 aux_sym_9925)
  have c₀ : (m.coeff : A.auxDef_212) ≠ 0 := fun h => m.coeff_ne_zero (Subtype.ext h)
  have c₁ := (map_ne_zero φ).2 c₀
  obtain ⟨m', hf, hx⟩ := ((aux_sym_6498 L _ _).2 _ _ bL c₁).1
  have hs (s : L →+* ℂ) : m'.integralRingHomAlgHomDef s = m.integralRingHomAlgHomDef (s.comp b) := by
    let _ := s.toAlgebra
    obtain ⟨σ, e⟩ : ∃ σ : AlgebraicClosure ℚ →+* ℂ, σ.comp (algebraMap L _) = s :=
      ⟨_, (IsAlgClosed.lift : AlgebraicClosure ℚ →ₐ[L] ℂ).comp_algebraMap⟩
    rw [← h_step_42480, ← ((aux_sym_6498 L _ _).1 m').2, hf, funext hx, ← e]
    exact (high.2 bL c₁ σ).symm.trans (low.2 aux_sym_9925 c₀ σ)
  have form (L' E : Type) [Field L'] [Field E] [Algebra L' E] [Algebra A.auxDef_212 E] [Algebra A'.auxDef_212 E]
      (h : ∀ x, algebraMap _ E (φ x) = algebraMap _ E x) : m'.kaehlerAlgHomCoeffDef L' E = m.kaehlerAlgHomCoeffDef L' E := by
    simp only [AuxNs1953.kaehlerAlgHomCoeffDef, hf, hx, h]
  have deg (L' : Type) [Field L'] [NumberField L'] (s : Set L') (H : ℝ) : auxDef_3860 m' s H ↔ auxDef_3860 m s H := by
    unfold auxDef_3860
    simp only [hs]
    rw [← AuxNs4712.finrank_ring_hom_eq_of_number_field_lem_5 (L := L) fun t => Real.log (m.integralRingHomAlgHomDef t).toReal / 2]
    rfl
  have dim : A'.dim = A.dim := by simpa using m₀.isTranscendenceBasis.cardinalMk_eq m'.isTranscendenceBasis
  have key (H : ℝ) : auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L A'.auxDef_212)) H ↔ auxDef_326 m H := by
    rw [← deg, ← form L _ fun _ => rfl, iff_of_intermediate_field_number_field_lem dim m' (fun s => hs s ▸ hm _) (q L A' 𝒢 hG) hN]
    refine ⟨(aux_lem_30098 _ K L _ _ φ m m' hC hx hf hs).2 H, fun ⟨L₁, _, _, a, h⟩ => ?_⟩
    obtain ⟨L₂, _, _, i, i₁, hi⟩ := AuxNs4712.aux_lem_6477 (K := K) (L := L) a
    refine ⟨L₂, inferInstance, inferInstance, i, fun L' E _ _ _ _ _ c hc => ?_⟩
    let _ : Algebra A.auxDef_212 E := ((algebraMap A'.auxDef_212 E).comp φ).toAlgebra
    have := AuxNs4712.of_ring_hom_lem_71 hC hc
    rw [RingHom.comp_assoc, show i.comp b = _ from hi, ← RingHom.comp_assoc] at this
    exact (deg _ _ _).2 (form L' E (fun _ => rfl) ▸ h L' E (c.comp i₁) this)
  obtain ⟨S, hS⟩ := (aux_lem_21381 K A).1
  obtain ⟨I, I₀, hI, -⟩ := (key _).2 (aux_lem_21726 0 K A S hS m hm)
  have ici : ∃ d, ∀ H, auxDef_3860 m (𝒩.aux_decl_480 (m.kaehlerAlgHomCoeffDef L A'.auxDef_212)) H ↔ d ≤ H :=
    ⟨_, fun H => ⟨fun ⟨_, _, e, h⟩ => SetLike.coe_injective (e.trans hI.symm) ▸ h, fun h => ⟨I, I₀, hI, h⟩⟩⟩
  obtain ⟨d, hd⟩ := ici
  have : numberFieldDef_118 m = d := (congrArg sInf (Set.ext fun H => (key H).symm.trans (hd H))).trans csInf_Ici
  exact this ▸ hd

theorem stableHeightWith_ack : auxDef_7964 fun g n d => ack 28 (g + n + d + 5) := fun n K _ A S hS m hm =>
  have h := aux_lem_21726 n K A S hS m hm
  have aux_sym_7911 : IsGLB (aux_sym_5639 m) _ := isGLB_csInf ⟨_, h⟩ ((aux_lem_1300 K A m hm).imp fun _ h => h.2)
  ⟨aux_sym_7911, aux_sym_7911.1 h⟩

end aux_sym_5167.aux_sym_6953.aux_sym_8254
