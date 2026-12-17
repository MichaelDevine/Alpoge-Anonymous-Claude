module
public import Proofs.Galois.GaloisNumberFieldIdeal15
public import Proofs.Galois.GaloisNumberFieldDistLe41
public import Proofs.Galois.GaloisNumberFieldAlgHomLe53
public import Proofs.Galois.GaloisNumberFieldAlgHomLe71
public import Proofs.Galois.GaloisNumberFieldAlgHomLe69
public import Proofs.Galois.GaloisNumberFieldAlgHom40

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field ZmodFinsetNs

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5829 : L ≃ₐ[ℚ] L} {σ : Type} [Fintype σ] [DecidableEq σ]
  {S : σ → AuxNs38 g} {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc aux_sym_5829 (q α) (S α).aux_sym_3831}
  {p : aux_sym_360 L} {s : σ → ℝ} {cS : ℕ}

theorem card_sum_le_of_dist_lem_2 (ST : AuxNs4477 w sc g aux_sym_5829 S hi q J p s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : ((p.1.P : ℕ) : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ}
    (hq : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ z) (hz : z ≤ sc.T) (hW : w.aux_sym_9065 ^ 10 ≤ sc.T)
    (π : 𝓞 L) (h_step_29517 : p.1.ι π = 0) (aux_sym_5293 : π ≠ 0) (h_step_36673 : NumberField.house (π : L) ≤ sc.T)
    (h_step_18973 : NumberField.house ((π : L)⁻¹) ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.D α * ST.h ^ 2)),
      AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
      dist ((w.aux_sym_195 p).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093))
        ((w.aux_sym_195 p).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 α ω))) ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093)) ≤ η)
    {h_step_2921 : σ → Type} [∀ α, Fintype (h_step_2921 α)] [∀ α, Nonempty (h_step_2921 α)]
    (X : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) (Rx : aux_sym_1797 → ∀ α, h_step_2921 α) (G : aux_sym_1797 → ST.AuxNs4832) (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G)) :
    ∃ (Y₀ : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α)) (X'' : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)),
      AuxNs2909 (aux_sym_352 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (Y₀ ω α))) ∧
      ∑ α, s α * (integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
            integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.aux_sym_5316.e + auxDef_1282 ST) +
            400 * ST.aux_sym_5316.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST)) -
          Fintype.card σ * (70 * ST.aux_sym_5316.e + 40 * auxDef_1282 ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.aux_sym_195 p).b (w.nnrealFinsetDef J fun α ω => X ω α)
          ((w.aux_sym_195 p).aux_sym_344 (aux_sym_4646 w.W (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            nnrealDef_171 ST s₀ G)) := by
  classical
  have hI : distDef_18 w.toAuxStruct6 := aux_lem_15449 w.toAuxStruct6
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith [sc.aux_sym_5686]
  have h_step_14040 : w.aux_sym_9065 ≤ sc.T := by
    rcases le_total w.aux_sym_9065 1 with h1 | h1
    · linarith
    · exact (le_self_pow₀ h1 (by norm_num : (10 : ℕ) ≠ 0)).trans hW
  have aux_sym_1661 : w.aux_sym_9065 ≤ ST.aux_sym_5316.T := by rw [ST.fld_1516.2.2.2.2]; linarith
  have h_step_38262 : ∀ α, (Fintype.card w.D : ℝ) * Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
  let U : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α) := fun ω => (G ω).1
  let V₀ : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : aux_sym_1797 → ∀ _ : σ, aux_sym_8728 w.D ST.h := fun ω => (G ω).2.2.1
  let Lt : aux_sym_1797 → ∀ α, aux_sym_8728 w.D (ST.D α) := fun ω => (G ω).2.2.2
  have hG : aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt)) = G := rfl
  have hU' : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, aux_sym_3543, h_step_38136, h_step_4784, h_step_27962, h_step_35262, h_step_6727, h_step_28378, h_step_8954, h_step_457, h_step_28405, h_step_21001, h_step_27321, h_step_53145⟩ :=
    aux_eq_lem_3790 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X Rx U V₀ H Lt hU'
  refine ⟨Y₀, auxDef_391 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π)
    (auxDef_10241 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀))
      U V₀, ?_, h_step_28378, ?_⟩
  · rw [← hG]; exact h_step_8954
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let aux_sym_3093 := zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀
    let Z := auxDef_10241 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h) ST.D (fun _ => π) X U aux_sym_3093
    let W := zmodDef_74 (fun _ => ST.h) ST.D H Lt Y₀
    let aux_sym_7338 : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (ST.aux_sym_2186 α) := fun α ω =>
      U ω α - zmodDef_268 (w.aux_decl_33 aux_sym_5829) (ST.aux_sym_2186 α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (aux_sym_3093 ω α))
    let aux_sym_1384 := w.nnrealFinsetDef_6 ST.aux_sym_2264 s' (fun α ω => U ω α)
    let e₀ := w.nnrealFinsetDef_6 ST.aux_sym_2264 s' aux_sym_7338
    let h_step_41388 := w.nnrealFinsetDef_6 ST.aux_sym_1681 s' (fun α ω => aux_sym_3093 ω α)
    let h_step_39580 := w.nnrealFinsetDef_6 ST.aux_sym_1681 s' (fun α ω => zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W ω α)
    let h_step_31259 := w.nnrealFinsetDef_6 ST.aux_sym_1681 s' (fun α ω => zmodDef_16 ST V₀ H Lt ω α)
    let κ : (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α)) × (∀ α, aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) → (∀ α, aux_sym_8728 w.D (q α)) :=
      fun uy α => zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (uy.1 α)) -
        zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (uy.2 α))
    let κ' : ST.AuxNs4832 → (∀ α, aux_sym_8728 w.D (q α)) :=
      fun gg α => zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (gg.1 α)) -
        zmodDef_268 (w.aux_decl_33 aux_sym_5829) (q α) (π * (ST.D α • aux_sym_1850 (w.aux_decl_33 aux_sym_5829) (gg.2.1 α)))
    let m : (aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) → w.W.M.F := fun E => aux_sym_4646 w.W (fun α ω => E ω α) s'
    let aux_sym_7616 : (aux_sym_1797 → ∀ α, aux_sym_8728 w.D (q α)) → w.W.M.F := fun E => w.nnrealFinsetDef J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = X := by
      funext ω α
      have := h_step_6727 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; abel
    have h_step_38512 : ∀ X' : ∀ α, aux_sym_1797 → aux_sym_8728 w.D (q α), w.nnrealFinsetDef J X' = w.nnrealFinsetDef_6 J (fun _ => 1) X' := fun X' => by
      simp only [AuxNs1686.nnrealFinsetDef, AuxNs1686.nnrealFinsetDef_6, one_smul]
    have h_step_51467 : Eqv aux_sym_7616 := by
      intro g E hE
      simp only [aux_sym_7616, h_step_38512]
      exact w.of_nnreal_lem_138 J _ g E hE
    have h_step_34274 : ∀ E, AuxNs2909 E → AuxNs3846 (aux_sym_7616 E) := fun E hE => by
      simp only [aux_sym_7616, h_step_38512]
      exact w.of_nnreal_lem_455 J _ hE
    have h_step_41165 : AuxNs2909 G := aux_sym_1069.aux_sym_10511 hU
    have hX : AuxNs2909 X := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113 hU)
    have h_step_55110 : AuxNs2909 U := by
      have h' : AuxNs2909 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H Lt))) := by rw [hG]; exact h_step_41165
      exact aux_sym_1069.aux_sym_9113 h'
    have h_step_45418 : AuxNs2909 aux_sym_3093 := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_10511 h_step_38136))
    have h_step_25831 : AuxNs2909 (zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W) := by
      rw [← h_step_53145]; exact h_step_45418.aux_decl_574 h_step_457
    obtain ⟨hn1, hn2, hn3, h_step_29335, h_step_42187⟩ := log_card_le_lem_119 ST h_step_38262 h_step_36673 hW
    obtain ⟨h_step_35947, h_step_41907, h_step_6780, h_step_36934, h_step_13112⟩ := aux_lem_16974 ST h_step_38262 h_step_36673 hW X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_step_39094, h_step_25633⟩ := aux_le_lem_9111 ST X Rx U V₀ H Lt Y₀ hv1
    obtain ⟨h_step_3278, h_step_24816⟩ := aux_le_lem_3657 ST (π := π) X Rx U V₀ H Lt Y₀ hv1 h_step_457 h_step_28405 h_step_21001 h_step_27321 h_step_53145
    have h_step_39497 : AuxNs2909 (fun ω α => aux_sym_7338 α ω) := h_step_41907
    have h_step_14657 : AuxNs2909 (zmodDef_16 ST V₀ H Lt) := h_step_39094
    have h_step_42526 : AuxNs2909 (aux_sym_352 Z (aux_sym_352 G Y₀)) := by rw [← hG]; exact aux_sym_3543
    have hZU : AuxNs2909 (aux_sym_352 Z (aux_sym_352 U (aux_sym_352 aux_sym_3093 W))) := h_step_38136
    have h_step_55333 : auxDef_10189 U G := by rw [← hG]; exact h_step_4784
    have h_step_4577 : auxDef_10189 aux_sym_3093 (aux_sym_352 G Y₀) := by rw [← hG]; exact h_step_27962
    have h_step_40416 : auxDef_10189 W (aux_sym_352 G Y₀) := by rw [← hG]; exact h_step_35262
    have heU : aux_sym_34 U aux_sym_1384 := w.of_nnreal_lem_291 ST.aux_sym_2264 s' h_step_55110
    have he₀ : aux_sym_34 (aux_sym_352 U aux_sym_3093) e₀ := by
      refine (w.of_nnreal_lem_291 ST.aux_sym_2264 s' h_step_39497).mono ?_
      intro ω ω' h
      have h1 : U ω = U ω' := (Prod.ext_iff.1 h).1
      have h2 : aux_sym_3093 ω = aux_sym_3093 ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [aux_sym_7338, h1, h2]
    have h_step_21259 : aux_sym_34 aux_sym_3093 h_step_41388 := w.of_nnreal_lem_291 ST.aux_sym_1681 s' h_step_45418
    have h_step_52918 : aux_sym_34 (aux_sym_352 aux_sym_3093 W) h_step_39580 := by
      refine (w.of_nnreal_lem_291 ST.aux_sym_1681 s' h_step_25831).mono ?_
      intro ω ω' h
      have h1 : aux_sym_3093 ω = aux_sym_3093 ω' := congrArg Prod.fst h
      have h2 : W ω = W ω' := congrArg Prod.snd h
      funext α j
      change aux_sym_3093 ω α j + (((W ω α j).val : ℕ) : ZMod _) = aux_sym_3093 ω' α j + (((W ω' α j).val : ℕ) : ZMod _)
      rw [h1, h2]
    have h_step_35023 : aux_sym_34 G h_step_31259 := by
      refine (w.of_nnreal_lem_291 ST.aux_sym_1681 s' h_step_14657).mono ?_
      intro ω ω' h
      funext α
      show zmodDef_16 ST V₀ H Lt ω α = zmodDef_16 ST V₀ H Lt ω' α
      have e : ∀ o, zmodDef_16 ST V₀ H Lt o =
          zmodDef_16 ST (fun _ => (G o).2.1) (fun _ => (G o).2.2.1) (fun _ => (G o).2.2.2) ω := fun o => rfl
      rw [e ω, e ω', h]
    have h_step_48896 : AuxNs3846 aux_sym_1384 := w.of_nnreal_lem_455 ST.aux_sym_2264 s' h_step_55110
    have h_step_47883 : AuxNs3846 e₀ := w.of_nnreal_lem_455 ST.aux_sym_2264 s' h_step_39497
    have h_step_46301 : AuxNs3846 h_step_41388 := w.of_nnreal_lem_455 ST.aux_sym_1681 s' h_step_45418
    have h_step_5675 : AuxNs3846 h_step_39580 := w.of_nnreal_lem_455 ST.aux_sym_1681 s' h_step_25831
    have h_step_11390 : AuxNs3846 h_step_31259 := w.of_nnreal_lem_455 ST.aux_sym_1681 s' h_step_14657
    have h_step_44511 : h_step_457 • h_step_41388 = h_step_39580 := by
      have := w.of_nnreal_lem_138 ST.aux_sym_1681 s' h_step_457 aux_sym_3093 h_step_45418
      exact this.trans (by rw [h_step_53145])
    have aux_sym_600 : dist ((w.aux_sym_195 p).aux_sym_344 (aux_sym_1384 ⊞₂ h_step_41388)) ((w.aux_sym_195 p).aux_sym_344 (e₀ ⊞₂ h_step_41388)) ≤ η := by
      have h_step_7918 : AuxNs2909 (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)) := aux_sym_1069.aux_sym_10511 h_step_38136
      obtain ⟨aux_sym_8118, hYW, h_step_55534⟩ := aux_sym_3104.1 h_step_7918
      obtain ⟨h_step_40752, -, -⟩ := aux_sym_3104.1 hYW
      have hUY : AuxNs2909 (aux_sym_352 U aux_sym_3093) :=
        aux_sym_3104.2 ⟨aux_sym_8118, h_step_40752, h_step_55534.mono (aux_sym_1069.aux_lem_22342 U) (aux_sym_1069.aux_sym_10186 aux_sym_3093 W)⟩
      let e : (∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α)) × (∀ α, aux_sym_8728 w.D (ST.D α * ST.h ^ 2)) ≃
          ∀ α, aux_sym_8728 w.D (ST.aux_sym_2186 α) × aux_sym_8728 w.D (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => aux_sym_3093 ω α) (aux_sym_1069.aux_lem_17925 hUY e)
    have hT : ST.aux_sym_5316.T = 2 * sc.T := ST.fld_1516.2.2.2.2
    have h_step_24658 : (∑ α, s α * integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.aux_sym_5316.e + auxDef_1282 ST))) ≤
        aux_sym_6129 (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z) := by
      have hpg := w.card_sum_le_of_nnreal_lem ST.aux_sym_2506 aux_sym_1661 ST.aux_sym_2264 ST.aux_sym_1681 hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) aux_sym_7338
        (fun α ω => aux_sym_3093 ω α) h_step_35947 h_step_6780 h_step_36934 hn1 h_step_13112
      have e2 : aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [aux_sym_7616, AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
      rw [e2]
      have hn : ST.aux_sym_5316.n = sc.n := ST.fld_1516.2.1
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.fld_2271.le (by linarith)).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * integralNnrealFinsetDef ST.aux_sym_5316.n (S α).aux_sym_3831
            (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) =
          ∑ α, s α * integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [auxDef_1282]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (aux_sym_7616 (aux_decl_574 h_step_457 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 w.W W)
        (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 w.W W) ≤
        Fintype.card σ * (70 * ST.aux_sym_5316.e + 40 * auxDef_1282 ST) := by
      have h_step_13705 : ∀ α, AuxNs2909 (fun ω => aux_decl_574 h_step_457 X ω α) := (aux_iff_lem_1763.1 (hX.aux_decl_574 h_step_457)).1
      have hps := w.dist_card_le_of_log_lem ST.aux_sym_2506 aux_sym_1661 (fun α ω => X ω α) (fun α ω => aux_decl_574 h_step_457 X ω α) (fun α ω => W ω α) h_step_29335
        h_step_3278 h_step_13705 (fun α d => -(π * aux_sym_1850 (w.aux_decl_33 aux_sym_5829) d)) hn1 h_step_42187 (fun α => (h_step_24816 α).trans hn2)
      have e1 : aux_sym_7616 (aux_decl_574 h_step_457 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => aux_decl_574 h_step_457 X ω α) := by
        rw [hXκ]; simp only [aux_sym_7616, AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
      have e2 : aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [aux_sym_7616, AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
      rw [e1, e2]
      exact hps
    have ho' : dist h_step_39580 h_step_31259 ≤ Fintype.card σ * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST) :=
      w.dist_card_le_of_nnreal_lem ST.aux_sym_1681 aux_sym_1661 hs'₀ (fun α ω => zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W ω α)
        (fun α ω => zmodDef_16 ST V₀ H Lt ω α) (aux_iff_lem_1763.1 h_step_25831).1 (aux_iff_lem_1763.1 h_step_14657).1 hn1
        (fun α => (h_step_25633 α).trans hn3)
    have h_step_49616 : ∀ B : aux_sym_788, B.Is W → -(∑ α, s α * integralNnrealFinsetDef_3 sc.n
        (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.aux_sym_5316.e * sc.T ^ 2)) ≤ aux_sym_6129 h_step_39580 (B.aux_sym_191 w.W) :=
      fun B hB => card_sum_le_of_log_lem ST hσ hs hs₀ hq hz _ (aux_iff_lem_1763.1 h_step_25831).1 W B hB
    have h_step_2350 : aux_sym_2804 ((aux_sym_1384 ⊞₂ h_step_39580) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      card_le_of_log_nnreal_lem ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => U ω α) h_step_55110
        (fun α ω => zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W ω α) h_step_25831 Z (aux_sym_1069.aux_sym_9113 hZU)
    have key := le_of_dist_nnreal_lem_8 hI p m (aux_sym_2680 s') (aux_sym_1350 hs'₀) (fun E hE => aux_lem_32886 s' hE) aux_sym_7616 h_step_51467 h_step_34274
      Z G Y₀ U aux_sym_3093 W h_step_42526 hZU h_step_55333 h_step_4577 h_step_40416 heU he₀ h_step_21259 h_step_52918 h_step_35023 h_step_48896 h_step_47883 h_step_46301 h_step_5675 h_step_11390 κ κ' h_step_457 h_step_28405 h_step_21001
      h_step_27321 h_step_44511 aux_sym_600 h_step_24658 ho ho' h_step_49616 h_step_2350
    have hB : aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef J fun α ω => X ω α := by
      simp only [aux_sym_7616]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = aux_sym_4646 w.W (fun α ω => auxDef_391 (w.aux_decl_33 aux_sym_5829) q ST.aux_sym_2186 (fun _ => ST.h)
        ST.D (fun _ => π) Z U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', auxDef_391]; abel
    have hR : (aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ s₀ • aux_sym_9505 w.W G = nnrealDef_171 ST s₀ G := rfl
    rw [hB, hM, hR] at key
    have hN : aux_sym_2804 (w.nnrealFinsetDef J fun α ω => X ω α) ≤ 3 * sc.T :=
      le_of_log_nnreal_lem_3 ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => X ω α) hX
    have h_step_25833 : 0 ≤ η := dist_nonneg.trans aux_sym_600
    have hΦ : 0 ≤ auxDef_1282 ST := Real.sqrt_nonneg _
    have he'' : 0 < ST.aux_sym_5316.e := ST.aux_sym_5316.aux_sym_1729
    have h_step_45706 : 0 ≤ (Fintype.card σ : ℝ) * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST) := by positivity
    have h_step_30653 : aux_sym_2804 (w.nnrealFinsetDef J fun α ω => X ω α) * (η + Fintype.card σ * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST)) ≤
        3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST)) :=
      mul_le_mul_of_nonneg_right hN (by linarith)
    have hsum : ∑ α, s α * (integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1)) =
        ∑ α, s α * integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 0) -
          ∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) ((p.1.P : ℕ)) (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, h_step_30653]

end aux_sym_9833.Field.AuxNs305
