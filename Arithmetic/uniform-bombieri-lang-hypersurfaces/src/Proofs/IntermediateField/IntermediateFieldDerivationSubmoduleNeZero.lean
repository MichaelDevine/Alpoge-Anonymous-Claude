import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationMatrixIff5
import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyIff9

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs5892.C
open IntermediateField Set Submodule AuxNs5267.aux_sym_2504.J aux_sym_9017.AuxNs6254 aux_sym_9017.AuxNs3425
open aux_sym_9017 (AuxStruct153 AuxNs15 aux_sym_6738 aux_sym_10287 Box AuxNs2754 AuxNs360 ht aux_sym_81 aux_sym_7755 alg_hom_lem_93)
open AuxNs2186.C (AuxNs402 aux_sym_6930 aux_sym_8442 aux_sym_4506 aux_sym_929 pull aux_sym_6083)
open AuxNs5946 (aux_sym_7787)
theorem aux_sym_4392 (aux_sym_4311 : aux_sym_9017.ringHomAlgHomOptionDef) (aux_sym_3605 : AuxNs2186.C.auxDef_5469) (aux_sym_10958 : AuxNs2186.C.auxDef_12463) (aux_sym_5709 : AuxNs2186.C.submoduleAlgHomDef_3) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1168 : aux_sym_9017.auxDef_3761) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) {k K M F σ β κ : Type} [Field k] [CharZero k] [Field K] [Field M] [Field F]
    [Algebra k K] [Algebra K M] [Algebra k M] [IsScalarTower k K M] [Algebra k F] [Algebra F M] [IsScalarTower k F M] [Algebra aux_sym_7787 k] [Algebra aux_sym_7787 F] [IsScalarTower aux_sym_7787 k F]
    [Fintype σ] [DecidableEq σ] [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ] {z : σ → K} {D : σ → Derivation k K K} {y : M} {E : Option σ → Derivation k M M} (f : AuxStruct153 z D)
    (top : adjoin K {y} = ⊤) (aux_sym_9634 : AuxStruct153 (Option.elim · y (algebraMap K M ∘ z)) E) (aux_sym_3939 : AuxNs15 aux_sym_7787 k) (ge : AuxNs360 k K) {μ : ValuationSubring K → ℕ} (aux_sym_4494 : aux_sym_929 k μ) {n N : ℕ}
    (aux_sym_3409 : Box k F (AuxNs402 D μ y n : Set M) N) {s : β → F} {v : κ → M} {aux_sym_4569 : κ → Derivation F M M} (aux_sym_7758 : IsTranscendenceBasis aux_sym_7787 s) (aux_sym_6865 : AuxStruct153 v aux_sym_4569) :
    ∃ (S τ : Type) (_ : Field S) (_ : Fintype τ) (_ : DecidableEq τ) (_ : Algebra M S) (_ : Algebra F S) (_ : Algebra aux_sym_7787 S) (_ : IsScalarTower F M S) (_ : IsScalarTower aux_sym_7787 F S)
      (ξ : τ → S) (Δ : β ⊕ τ ⊕ κ → Derivation aux_sym_7787 S S) (a c : M), AuxStruct153 (Sum.elim (algebraMap F S ∘ s) (Sum.elim ξ (algebraMap M S ∘ v))) Δ ∧ a ≠ 0 ∧ (y ^ 2)⁻¹ * c ≠ 0 ∧
      (∀ O, aux_sym_10287 F O → ∀ m g, aux_sym_6738 E O m g 1 → aux_sym_6738 aux_sym_4569 O m (g * c ^ m) 1) ∧ ∀ p (x : Fin p → M), ∃ Ψ : ℕ → ℕ → Submodule F S,
        aux_sym_8442 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ ∧ AuxNs2754 (Ψ n 0) (algebraMap M S a) ξ N ∧ (∀ w, ∀ g ∈ AuxNs402 D μ y w, algebraMap M S g ∈ Ψ w 0) ∧
        (IsEmpty κ → ∀ w, (∀ i, ξ i ∈ Ψ w 0) → Algebra.IsAlgebraic (adjoin k (AuxNs402 D μ y w : Set M)) M) ∧
        ∀ w, ∀ q ∈ AuxNs402 D μ y w, (∀ i, q * x i ∈ AuxNs402 D μ y w) → ∀ w' d g, algebraMap M S g ∈ Ψ w' d → q ^ d * g ∈ span F (AuxNs402 D μ y (w' + w * d) : Set M) := by
  obtain ⟨Ω, L, S, τ, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, O, φ, t, z', ξ, aux_sym_444, j, a, fr, aux_sym_3795, hξ, aux_sym_7827, tt, aux_sym_6357, un, aux_sym_6786, lo, hc, hs, hx, hj, hF, aux_sym_5436, hV, a0, hγ⟩ :=
    aux_sym_4311 k F M aux_sym_3939 aux_sym_9634.fg (aux_sym_3431 f.tb ge top aux_sym_9634.tb) _ N aux_sym_3409 β κ s v aux_sym_7758 aux_sym_6865.tb
  have := aux_sym_7755 k Ω
  obtain ⟨aux_sym_8539, aux_sym_3303, -⟩ := (aux_sym_7649 aux_sym_7787 L aux_sym_7827 _ _ aux_sym_6357.1).1
  obtain ⟨c, E', c0, g', tr, tg⟩ := aux_sym_7444 aux_sym_7649 aux_sym_1168 aux_sym_9634 aux_sym_3795 aux_sym_6865 fr tt hξ aux_sym_3303
  obtain ⟨K', j', fr', h_step_48080, hj', top'⟩ := aux_sym_60 j f.tb top fr.1 (g'.tb.1.comp some (Option.some_injective σ))
  obtain ⟨D', f', -⟩ := (aux_sym_7649 Ω K' (of_alg_hom_lem_213 j' f.fg fr'.1) _ _ h_step_48080).1
  obtain ⟨𝒱, I, aux_sym_6568, h_step_25668, mU⟩ := aux_sym_10958 Ω K' L σ _ D' (j y) E' f' top' (by rw [opt j j' hj' y z]; exact g') (pull μ j'.toRingHom)
  have R : ∀ w, AuxNs402 D' (pull μ j'.toRingHom) (j y) w = span Ω (j '' AuxNs402 D μ y w) := aux_decl_194 j hj' (fun m => (aux_sym_3605 k Ω K' K j' ge fr' σ z D D' f f').1 μ m aux_sym_4494) y
  simp only [R] at mU
  have h_step_43669 : (y ^ 2)⁻¹ * c ≠ 0 := mul_ne_zero (inv_ne_zero (pow_ne_zero 2 (aux_sym_9634.tb.1.ne_zero none))) c0
  have hY : ∀ i, ∃ h, φ ⟨Sum.elim ξ (j ∘ v) i, h⟩ = Sum.elim aux_sym_444 (algebraMap M S ∘ v) i := by
    rintro (i | i)
    exacts [hx i, hj _]
  obtain ⟨aux_sym_2800, h_step_48601⟩ := aux_sym_4856 aux_sym_1466 aux_sym_7827 aux_sym_6357 aux_sym_6786 lo hc (s := algebraMap F S ∘ s) hs hY
  obtain ⟨Δ, h_step_21083, -⟩ := (aux_sym_7649 aux_sym_7787 S aux_sym_2800 _ _ h_step_48601).1
  refine ⟨S, τ, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, ‹_›, aux_sym_444, Δ, a, c, h_step_21083, a0, h_step_43669, tr, fun p x => ?_⟩
  obtain ⟨ε, hε⟩ := aux_sym_1166 (u := algebraMap Ω L ∘ t) (s := algebraMap F S ∘ s) hs hY
  have gj : ∀ g, (j g, algebraMap M S g) ∈ aux_sym_8744 φ := fun g => aux_lem_12392.2 (hj g)
  obtain ⟨hΘ, h_step_49177⟩ : ∃ h, φ ⟨algebraMap Ω L (t none) * ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)), h⟩ = algebraMap M S ((y ^ 2)⁻¹ * c) :=
    aux_lem_12392.1 (by rw [mul_inv_cancel_left₀ un.1]; exact gj _)
  obtain ⟨Ψ, aux_sym_1303, hΨ⟩ := aux_sym_5709 L S (Option β ⊕ τ ⊕ κ) (β ⊕ τ ⊕ κ) O φ (Sum.elim (algebraMap Ω L ∘ t) (Sum.elim ξ (j ∘ v))) (Sum.inl none) aux_sym_8539 ε _ Δ aux_sym_6786 lo hc aux_sym_3303 aux_sym_6357 un hε h_step_21083 𝒱 I ((algebraMap Ω L (t none))⁻¹ * j ((y ^ 2)⁻¹ * c)) (j y) hΘ F (Fin p)
    (fun i => ⟨j (x i), (hj (x i)).1⟩) (fun U m => ⟨aux_sym_9017.aux_sym_10287.aux_decl_44 (aux_sym_6568 U m).1, tg U y _ (tt.1.ne_zero none) (aux_sym_6568 U m).1 (aux_sym_6568 U m).2⟩) h_step_25668 (h_step_49177.trans_ne ((map_ne_zero _).2 h_step_43669))
    (hF.le.trans (image_mono fun g q U m => by
      obtain ⟨r, q⟩ := q
      rw [← q]
      exact (aux_sym_6568 U m).1.2 r))
  have ex : (φ ∘ fun i => (⟨j (x i), (hj (x i)).1⟩ : O)) = algebraMap M S ∘ x := funext fun i => (hj (x i)).2
  replace aux_sym_1303 : aux_sym_8442 Δ (algebraMap M S ((y ^ 2)⁻¹ * c)) (algebraMap M S ∘ x) Ψ := by rw [← ex, ← h_step_49177]; exact aux_sym_1303
  have h_step_14387 : ∀ w d b, b ∈ Ψ w d ↔ ∃ g, ((∀ U ∈ 𝒱, U.valuation g ≤ ht (j ∘ x) U ^ d) ∧ I.valuation g ≤ I.valuation (j y) ^ w * ht (j ∘ x) I ^ d) ∧ (g, b) ∈ aux_sym_8744 φ := fun w d b => by
    rw [← SetLike.mem_coe, hΨ, iff_of_ring_hom_lem_26]
    rfl
  have m0 : ∀ w b, b ∈ Ψ w 0 ↔ ∃ g ∈ span Ω (j '' AuxNs402 D μ y w), (g, b) ∈ aux_sym_8744 φ := fun w b => by
    simp only [h_step_14387, pow_zero, mul_one, mU, ValuationSubring.valuation_le_one_iff]
  refine ⟨Ψ, aux_sym_1303, ⟨(map_ne_zero _).2 a0, fun γ l => (m0 _ _).2 (iff_of_ring_hom_lem_26.1 (hγ γ l))⟩, fun w g m => (m0 _ _).2 ⟨j g, subset_span ⟨g, m, rfl⟩, gj g⟩, fun _ w h => ?_, fun w q aux_sym_1323 aux_sym_1492 w' d g h => ?_⟩
  · choose G m e' using fun i => (m0 _ _).1 (h i)
    refine of_alg_hom_card_lem_2 j _ (alg_hom_lem_93 aux_sym_3795 aux_sym_6865.tb) (up (φ := φ) (E := M) (fun c b h => ?_) e' aux_sym_5436) (fun i => aux_sym_4051 (m i)) (by simp)
    obtain ⟨d, rfl⟩ := hF.ge (iff_of_ring_hom_lem_26.2 ⟨_, ⟨c, rfl⟩, h⟩)
    exact ⟨_, (IsScalarTower.algebraMap_apply F M S d).symm⟩
  · obtain ⟨G, ⟨aux_sym_8407, aux_sym_6691⟩, e'⟩ := (h_step_14387 _ _ _).1 h
    have p1 := (mU w _).1 (subset_span ⟨q, aux_sym_1323, rfl⟩)
    have p2 := fun i => (mU w (j q * (j ∘ x) i)).1 (subset_span ⟨_, aux_sym_1492 i, map_mul _ _ _⟩)
    refine aux_decl_209 aux_sym_5436 (hV _ (iff_of_ring_hom_lem_26.2 ⟨j q ^ d * G, (mU _ _).2 ⟨fun U m => (U.valuation_le_one_iff _).1 ?_, ?_⟩, ?_⟩))
    · exact (aux_sym_9261 ((U.valuation_le_one_iff _).2 (p1.1 U m)) (fun i => (U.valuation_le_one_iff _).2 ((p2 i).1 U m)) ((aux_sym_8407 U m).trans_eq (one_mul _).symm)).trans_eq (by rw [one_pow, one_mul])
    · rw [pow_add, pow_mul]
      exact aux_sym_9261 p1.2 (fun i => (p2 i).2) aux_sym_6691
    · rw [map_mul, ← map_pow]
      exact mul_mem (gj (q ^ d)) e'
theorem aux_sym_9460 (aux_sym_4311 : aux_sym_9017.ringHomAlgHomOptionDef) (aux_sym_3605 : AuxNs2186.C.auxDef_5469) (aux_sym_10958 : AuxNs2186.C.auxDef_12463) (aux_sym_5709 : AuxNs2186.C.submoduleAlgHomDef_3) (aux_sym_1171 : AuxNs2186.C.auxDef_14011) (aux_sym_6458 : AuxNs2186.C.auxDef_11313) (aux_sym_3328 : AuxNs2186.C.auxDef_10035) (aux_sym_10069 : AuxNs2186.C.auxDef_4962) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1168 : aux_sym_9017.auxDef_3761)
    (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) : AuxNs2186.C.algHomDef_81 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E f top aux_sym_9634 _ μ l F _ _ _ _ aux_sym_3939 ge _ aux_sym_4494 lw lam W aux_sym_5737 aux_sym_3409
  classical
  have := aux_sym_7755 k F
  let _ : Algebra aux_sym_7787 F := ((algebraMap k F).comp (algebraMap aux_sym_7787 k)).toAlgebra
  have : IsScalarTower aux_sym_7787 k F := .of_algebraMap_eq fun _ => rfl
  have aux_sym_5389 : AuxNs15 k F := by
    obtain ⟨_, _, _, _, _, _, _, _, T, -⟩ := aux_sym_3409
    exact T.fg
  have aux_sym_6060 := aux_sym_9017.AuxNs15.top F aux_sym_9634.fg
  obtain ⟨β, _, s, aux_sym_7758⟩ := aux_sym_9017.AuxNs6253.aux_exists_lem_105 (aux_sym_3939.trans aux_sym_5389)
  have := Fintype.ofFinite β
  refine ⟨fun aux_sym_6786 => ?_, fun ι κ _ _ b g w m m0 hb hh => ?_⟩
  · let v : Empty → M := Empty.elim
    have : Algebra.IsAlgebraic (Algebra.adjoin F (range v)) M := ⟨fun a => by
      obtain ⟨c, rfl⟩ := aux_sym_6786 a
      exact isAlgebraic_algebraMap (algebraMap F (Algebra.adjoin F (range v)) c)⟩
    obtain ⟨aux_sym_4569, aux_sym_6865, -⟩ := (aux_sym_7649 F M aux_sym_6060 _ _ (Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite F v (by simp))).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, h_step_21083, a0, h_step_43669, -, H⟩ := aux_sym_4392 aux_sym_4311 aux_sym_3605 aux_sym_10958 aux_sym_5709 aux_sym_7649 aux_sym_1168 aux_sym_1466 f top aux_sym_9634 aux_sym_3939 ge aux_sym_4494 aux_sym_3409 aux_sym_7758 aux_sym_6865
    obtain ⟨Ψ, aux_sym_1303, aux_sym_10622, -, H, -⟩ := H 0 Fin.elim0
    refine H inferInstance _ fun i => ?_
    obtain ⟨g, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ := aux_sym_653 rfl h_step_21083 aux_sym_6786 h_step_43669 aux_sym_5737 aux_sym_10622.1 aux_sym_10622.2 i
    exact aux_sym_9620 _ (aux_sym_1303.ext _ 1 g W 1 lam (lam * W) 0 aux_sym_1323 aux_sym_5737 rfl 0 (by simp) (by rwa [mul_comm W lam, mul_zero]) aux_sym_4257)
  · obtain ⟨κ', _, v, aux_sym_5955⟩ := aux_sym_9017.AuxNs6253.aux_exists_lem_105 aux_sym_6060
    have := Fintype.ofFinite κ'
    obtain ⟨aux_sym_4569, aux_sym_6865, -⟩ := (aux_sym_7649 F M aux_sym_6060 _ _ aux_sym_5955).1
    obtain ⟨S, τ, _, _, _, _, _, _, _, _, ξ, Δ, a, c, h_step_21083, a0, h_step_43669, tr, H⟩ := aux_sym_4392 aux_sym_4311 aux_sym_3605 aux_sym_10958 aux_sym_5709 aux_sym_7649 aux_sym_1168 aux_sym_1466 f top aux_sym_9634 aux_sym_3939 ge aux_sym_4494 aux_sym_3409 aux_sym_7758 aux_sym_6865
    obtain ⟨N, x, h_step_4977⟩ := aux_sym_3328 F M aux_sym_6060 κ' v aux_sym_4569 aux_sym_6865 ι κ _ b g m (aux_sym_6458 F M aux_sym_6060 κ' v aux_sym_4569 aux_sym_6865 ι κ _ b g m m0 h_step_43669 fun O d j h => ⟨fun π u => by
      rw [mul_pow, ← mul_assoc, mul_right_comm]
      exact tr O d _ _ ((hh O d j h).1 π u), fun q => by
      rw [mul_pow, ← mul_assoc]
      exact tr O d _ _ ((hh O d j h).2 q)⟩)
    obtain ⟨Ψ, aux_sym_1303, aux_sym_10622, mem, -, H⟩ := H N x
    obtain ⟨d, hd⟩ := aux_sym_1171 F M S β τ κ' s ξ v aux_sym_4569 Δ aux_sym_7758 aux_sym_6865 h_step_21083 N x Ψ ι κ _ a b g m w lam W aux_sym_1303 h_step_43669 h_step_4977 (fun i => mem _ _ (hb i)) ⟨aux_sym_10622.1, fun γ h => aux_sym_10622.2 γ fun i => (h i).trans (by omega)⟩
    obtain ⟨v1, J₀, -, v2, -⟩ := aux_sym_10069 k K M σ z D y E f top aux_sym_9634 μ l aux_sym_4494 lw
    obtain ⟨w₀, q, q0, aux_sym_1323, aux_sym_1492⟩ := den (U := AuxNs402 D μ y) (subset_span ⟨0, le_rfl, 1, subset_span fun O _ π _ => aux_sym_9017.aux_sym_7083.2 (by simp), by simp⟩) (fun c c' => (v1 c c').2) v2 x Finset.univ
    refine ⟨w₀ * d, fun J => ⟨q ^ d * a ^ (m * J), mul_ne_zero (pow_ne_zero _ q0) (pow_ne_zero _ a0), fun u h => ?_⟩⟩
    rw [mul_assoc (q ^ d)]
    exact H w₀ q aux_sym_1323 (fun i => aux_sym_1492 i (Finset.mem_univ i)) _ d _ (hd J u h)
end AuxNs2186.AuxNs5892.C
