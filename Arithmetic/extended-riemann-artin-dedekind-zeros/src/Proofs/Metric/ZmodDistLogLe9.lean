module

public import Proofs.ZMod.ZmodLogNnreal3
public import Proofs.Metric.DistNnrealLe5
import Proofs.Metric.DistNnrealEq6
import Proofs.ZMod.ZmodLogNnrealLe2
import Proofs.ZMod.ZmodNnrealFinsetEq
import Proofs.ZMod.ZmodLogNnrealLe3
import Proofs.ZMod.ZmodLogNnreal2

@[expose] public section

noncomputable section
open scoped NNReal BigOperators
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 ZmodNnrealNs6

variable {w : AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {σ : Type} [Fintype σ] [DecidableEq σ] {S : σ → AuxNs38 g}
  {hi : σ → ℝ} {q : σ → ℕ} [∀ α, NeZero (q α)] {J : ∀ α, w.AuxNs3805 sc (q α) (S α).aux_sym_3831} {P : Nat.Primes}
  {s : σ → ℝ} {cS : ℕ}

theorem card_sum_le_of_dist_lem_2 (ST : AuxNs4477 w sc g S hi q J P s cS)
    (h_step_26655 : ∀ α, (S α).AuxNs1162 (hi α)) (hf : ∀ α i, (S α).f i ≤ sc.n) (hP : (P : ℝ) ≤ sc.T)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T) (hs : ∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T)
    {s₀ : ℝ≥0} (hs₀ : ∀ α, s α ≤ s₀) (h_step_55897 : (s₀ : ℝ) ≤ g.β * sc.T) {z : ℝ} (hq : ∀ α, Real.log (q α) ≤ z)
    (hz : z ≤ sc.T) {η : ℝ}
    (hη : ∀ (U : ∀ α, aux_sym_1797 → ZMod (ST.aux_sym_2186 α)) (aux_sym_3093 : ∀ α, aux_sym_1797 → ZMod (ST.D α * ST.h ^ 2)),
      AuxNs2909 (fun ω α => (U α ω, aux_sym_3093 α ω)) →
      dist ((w.A.pl P).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal) U ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093))
        ((w.A.pl P).aux_sym_344 (w.nnrealFinsetDef_6 ST.aux_sym_2264 (fun α => (s α).toNNReal)
            (fun α ω => U α ω - ((P * (aux_sym_3093 α ω).val : ℕ) : ZMod (ST.aux_sym_2186 α))) ⊞₂
          w.nnrealFinsetDef_6 ST.aux_sym_1681 (fun α => (s α).toNNReal) aux_sym_3093)) ≤ η)
    {v : σ → ℕ} [∀ α, NeZero (v α)] (X : aux_sym_1797 → ∀ α, ZMod (q α)) (Rx : aux_sym_1797 → ∀ α, Fin (v α))
    (G : aux_sym_1797 → ST.AuxNs4832) (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) G)) :
    ∃ (Y₀ : aux_sym_1797 → ∀ α, ZMod (ST.D α)) (X'' : aux_sym_1797 → ∀ α, ZMod (q α)),
      AuxNs2909 (aux_sym_352 (fun ω α => ((X'' ω α, Y₀ ω α), Rx ω α)) G) ∧
      (∀ ω α, X ω α = X'' ω α - ((P * (Y₀ ω α).val : ℕ) : ZMod (q α))) ∧
      ∑ α, s α * (integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) -
            integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1)) -
          Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.aux_sym_5316.e + auxDef_1282 ST) +
            400 * ST.aux_sym_5316.e * sc.T ^ 2) -
          3 * sc.T * (η + Fintype.card σ * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST)) -
          Fintype.card σ * (70 * ST.aux_sym_5316.e + 40 * auxDef_1282 ST) * (10 * s₀ * √(Fintype.card σ * z)) ≤
        (w.A.pl P).b (w.nnrealFinsetDef J fun α ω => X ω α)
          ((w.A.pl P).aux_sym_344 (aux_sym_4646 w.A.toAuxStruct53 (fun α ω => X'' ω α) (fun α => (s α).toNNReal) ⊞₂
            nnrealDef_171 ST s₀ G)) := by
  classical
  have hI : distDef_18 w.A := fun ℓ x x' hx hx' => dist_eq_lem_26 w.exact ℓ hx hx'
  let U : aux_sym_1797 → ∀ α, ZMod (ST.aux_sym_2186 α) := fun ω => (G ω).1
  let V₀ : aux_sym_1797 → ∀ _ : σ, ZMod (ST.h ^ 2) := fun ω => (G ω).2.1
  let H : aux_sym_1797 → ∀ _ : σ, ZMod ST.h := fun ω => (G ω).2.2.1
  let L : aux_sym_1797 → ∀ α, ZMod (ST.D α) := fun ω => (G ω).2.2.2
  have hG : aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L)) = G := rfl
  have hU' : AuxNs2909 (aux_sym_352 (aux_sym_352 X Rx) (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L)))) := by rw [hG]; exact hU
  obtain ⟨Y₀, hv1, aux_sym_3543, h_step_38136, h_step_4784, h_step_27962, h_step_35262, h_step_6727, h_step_28378, h_step_8954, h_step_457, h_step_28405, h_step_21001, h_step_27321, h_step_53145⟩ :=
    zmod_eq_lem_166 q ST.aux_sym_2186 (fun _ => ST.h) ST.D v P X Rx U V₀ H L hU'
  refine ⟨Y₀, auxDef_391 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P
    (auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀)) U V₀, ?_, h_step_28378, ?_⟩
  · rw [← hG]; exact h_step_8954
  ·
    set s' : σ → ℝ≥0 := fun α => (s α).toNNReal with hs'
    have hs'₀ : ∀ α, s' α ≤ s₀ := fun α => Real.toNNReal_le_iff_le_coe.2 (hs₀ α)
    let Z := auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀)
    let aux_sym_3093 := zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀
    let W := zmodDef_74 (fun _ => ST.h) ST.D H L Y₀
    let aux_sym_7338 : ∀ α, aux_sym_1797 → ZMod (ST.aux_sym_2186 α) := fun α ω => U ω α - ((P * (aux_sym_3093 ω α).val : ℕ) : ZMod (ST.aux_sym_2186 α))
    let aux_sym_1384 := w.nnrealFinsetDef_6 ST.aux_sym_2264 s' (fun α ω => U ω α)
    let e₀ := w.nnrealFinsetDef_6 ST.aux_sym_2264 s' aux_sym_7338
    let h_step_41388 := w.nnrealFinsetDef_6 ST.aux_sym_1681 s' (fun α ω => aux_sym_3093 ω α)
    let h_step_39580 := w.nnrealFinsetDef_6 ST.aux_sym_1681 s' (fun α ω => zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W ω α)
    let h_step_31259 := w.nnrealFinsetDef_6 ST.aux_sym_1681 s' (fun α ω => zmodDef_16 ST V₀ H L ω α)
    let κ : (∀ α, ZMod (ST.aux_sym_2186 α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) → (∀ α, ZMod (q α)) :=
      fun uy α => (((uy.1 α).val : ℕ) : ZMod (q α)) - ((P * (uy.2 α).val : ℕ) : ZMod (q α))
    let κ' : ST.AuxNs4832 → (∀ α, ZMod (q α)) :=
      fun gg α => (((gg.1 α).val : ℕ) : ZMod (q α)) - ((P * ST.D α * (gg.2.1 α).val : ℕ) : ZMod (q α))
    let m : (aux_sym_1797 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => aux_sym_4646 w.A.toAuxStruct53 (fun α ω => E ω α) s'
    let aux_sym_7616 : (aux_sym_1797 → ∀ α, ZMod (q α)) → w.A.M.F := fun E => w.nnrealFinsetDef J fun α ω => E ω α
    have hXκ : (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = X := by
      funext ω α
      have := h_step_6727 ω α
      simp only [Pi.add_apply, κ]
      rw [this]; ring
    have h_step_38512 : ∀ X' : ∀ α, aux_sym_1797 → ZMod (q α), w.nnrealFinsetDef J X' = w.nnrealFinsetDef_6 J (fun _ => 1) X' := fun X' => by
      simp only [AuxNs1686.nnrealFinsetDef, AuxNs1686.nnrealFinsetDef_6, one_smul]
    have h_step_51467 : Eqv aux_sym_7616 := by
      intro g E hE
      simp only [aux_sym_7616, h_step_38512]
      exact w.of_nnreal_lem_138 J _ g E hE
    have h_step_34274 : ∀ E, AuxNs2909 E → (aux_sym_7616 E).aux_sym_181 = 0 := fun E hE => by
      simp only [aux_sym_7616, h_step_38512]
      exact w.of_nnreal_lem_455 J _ hE
    have h_step_41165 : AuxNs2909 G := aux_sym_1069.aux_sym_10511 hU
    have hX : AuxNs2909 X := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_9113 hU)
    have h_step_55110 : AuxNs2909 U := by
      have h' : AuxNs2909 (aux_sym_352 U (aux_sym_352 V₀ (aux_sym_352 H L))) := by rw [hG]; exact h_step_41165
      exact aux_sym_1069.aux_sym_9113 h'
    have h_step_45418 : AuxNs2909 aux_sym_3093 := aux_sym_1069.aux_sym_9113 (aux_sym_1069.aux_sym_10511 (aux_sym_1069.aux_sym_10511 h_step_38136))
    have h_step_25831 : AuxNs2909 (zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W) := by
      rw [← h_step_53145]; exact h_step_45418.aux_decl_574 h_step_457
    have h_step_38262 : ∀ α, Real.log (q α) ≤ sc.T := fun α => (hq α).trans hz
    obtain ⟨hn1, hn2, hn3, h_step_29335, h_step_42187⟩ := log_card_le_lem_119 ST h_step_38262
    obtain ⟨h_step_35947, h_step_41907, h_step_6780, h_step_36934, h_step_13112⟩ := aux_lem_16974 ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨h_step_39094, h_step_25633⟩ := aux_le_lem_9111 ST X Rx U V₀ H L Y₀ hv1
    obtain ⟨h_step_3278, h_step_24816⟩ := aux_le_lem_3657 ST X Rx U V₀ H L Y₀ hv1 h_step_457 h_step_28405 h_step_21001 h_step_27321 h_step_53145
    have h_step_39497 : AuxNs2909 (fun ω α => aux_sym_7338 α ω) := h_step_41907
    have h_step_14657 : AuxNs2909 (zmodDef_16 ST V₀ H L) := h_step_39094
    have h_step_42526 : AuxNs2909 (aux_sym_352 Z (aux_sym_352 G Y₀)) := by rw [← hG]; exact aux_sym_3543
    have hZU : AuxNs2909 (aux_sym_352 Z (aux_sym_352 U (aux_sym_352 aux_sym_3093 W))) := h_step_38136
    have h_step_55333 : auxDef_10189 U G := by rw [← hG]; exact h_step_4784
    have h_step_4577 : auxDef_10189 aux_sym_3093 (aux_sym_352 G Y₀) := by rw [← hG]; exact h_step_27962
    have hW : auxDef_10189 W (aux_sym_352 G Y₀) := by rw [← hG]; exact h_step_35262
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
      have h1 : aux_sym_3093 ω = aux_sym_3093 ω' := (Prod.ext_iff.1 h).1
      have h2 : W ω = W ω' := (Prod.ext_iff.1 h).2
      funext α
      simp only [zmodDef_116, h1, h2]
    have h_step_35023 : aux_sym_34 G h_step_31259 := by
      refine (w.of_nnreal_lem_291 ST.aux_sym_1681 s' h_step_14657).mono ?_
      intro ω ω' h
      funext α
      simp only [zmodDef_16, V₀, H, L, h]
    have h_step_48896 : aux_sym_1384.aux_sym_181 = 0 := w.of_nnreal_lem_455 ST.aux_sym_2264 s' h_step_55110
    have h_step_47883 : e₀.aux_sym_181 = 0 := w.of_nnreal_lem_455 ST.aux_sym_2264 s' h_step_39497
    have h_step_46301 : h_step_41388.aux_sym_181 = 0 := w.of_nnreal_lem_455 ST.aux_sym_1681 s' h_step_45418
    have h_step_5675 : h_step_39580.aux_sym_181 = 0 := w.of_nnreal_lem_455 ST.aux_sym_1681 s' h_step_25831
    have h_step_11390 : h_step_31259.aux_sym_181 = 0 := w.of_nnreal_lem_455 ST.aux_sym_1681 s' h_step_14657
    have h_step_44511 : h_step_457 • h_step_41388 = h_step_39580 := by
      have := w.of_nnreal_lem_138 ST.aux_sym_1681 s' h_step_457 aux_sym_3093 h_step_45418
      exact this.trans (by rw [h_step_53145])
    have aux_sym_600 : dist ((w.A.pl P).aux_sym_344 (aux_sym_1384 ⊞₂ h_step_41388)) ((w.A.pl P).aux_sym_344 (e₀ ⊞₂ h_step_41388)) ≤ η := by
      have h_step_7918 : AuxNs2909 (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)) := aux_sym_1069.aux_sym_10511 h_step_38136
      obtain ⟨aux_sym_8118, hYW, h_step_55534⟩ := aux_sym_3104.1 h_step_7918
      obtain ⟨h_step_40752, -, -⟩ := aux_sym_3104.1 hYW
      have hUY : AuxNs2909 (aux_sym_352 U aux_sym_3093) :=
        aux_sym_3104.2 ⟨aux_sym_8118, h_step_40752, h_step_55534.mono (aux_sym_1069.aux_lem_22342 U) (aux_sym_1069.aux_sym_10186 aux_sym_3093 W)⟩
      let e : (∀ α, ZMod (ST.aux_sym_2186 α)) × (∀ α, ZMod (ST.D α * ST.h ^ 2)) ≃
          ∀ α, ZMod (ST.aux_sym_2186 α) × ZMod (ST.D α * ST.h ^ 2) :=
        { toFun := fun p α => (p.1 α, p.2 α), invFun := fun f => (fun α => (f α).1, fun α => (f α).2),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl }
      exact hη (fun α ω => U ω α) (fun α ω => aux_sym_3093 ω α) (aux_sym_1069.aux_lem_17925 hUY e)
    have h_step_24658 : (∑ α, s α * integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) -
        Fintype.card σ * s₀ * (10000 * √(2 * sc.T) * (ST.aux_sym_5316.e + auxDef_1282 ST))) ≤
        aux_sym_6129 (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z) := by
      have hpg := w.card_sum_le_of_nnreal_lem ST.aux_sym_2506 ST.aux_sym_2264 ST.aux_sym_1681 hs'₀ (fun α ω => X ω α) (fun α ω => Z ω α) aux_sym_7338
        (fun α ω => aux_sym_3093 ω α) h_step_35947 h_step_6780 h_step_36934 hn1 h_step_13112
      have e2 : aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [aux_sym_7616, AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
      rw [e2]
      have hn : ST.aux_sym_5316.n = sc.n := ST.fld_1516.2.1
      have hT : ST.aux_sym_5316.T = 2 * sc.T := ST.fld_1516.2.2.2.2
      have hs0 : ∀ α, 0 ≤ s α := fun α => by
        rcases hs α with h | h
        · exact h.ge
        · exact (div_nonneg g.fld_2271.le (by linarith [sc.aux_sym_5686])).trans h.1
      have hsum : ∑ α, ((s' α : ℝ≥0) : ℝ) * integralNnrealFinsetDef ST.aux_sym_5316.n (S α).aux_sym_3831
            (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) =
          ∑ α, s α * integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) := by
        rw [hn]; congr 1; funext α; rw [hs', Real.coe_toNNReal _ (hs0 α)]
      simp only [auxDef_1282]
      rw [hsum, hT] at hpg
      rw [hT]
      exact hpg
    have ho : dist (aux_sym_7616 (aux_decl_574 h_step_457 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 W)
        (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 w.A.toAuxStruct53 W) ≤
        Fintype.card σ * (70 * ST.aux_sym_5316.e + 40 * auxDef_1282 ST) := by
      have h_step_13705 : ∀ α, AuxNs2909 (fun ω => aux_decl_574 h_step_457 X ω α) := (aux_iff_lem_1763.1 (hX.aux_decl_574 h_step_457)).1
      have hps := w.dist_card_le_of_log_lem ST.aux_sym_2506 (fun α ω => X ω α) (fun α ω => aux_decl_574 h_step_457 X ω α) (fun α ω => W ω α) h_step_29335 h_step_3278
        h_step_13705 (fun α d => -((P : ℤ) * (d.val : ℤ))) hn1 h_step_42187 (fun α => (h_step_24816 α).trans hn2)
      have e1 : aux_sym_7616 (aux_decl_574 h_step_457 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => aux_decl_574 h_step_457 X ω α) := by
        rw [hXκ]; simp only [aux_sym_7616, AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
      have e2 : aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef ST.aux_sym_2506 (fun α ω => X ω α) := by
        rw [hXκ]; simp only [aux_sym_7616, AuxNs1686.nnrealFinsetDef, ST.aux_sym_6057]
      rw [e1, e2]
      exact hps
    have ho' : dist h_step_39580 h_step_31259 ≤ Fintype.card σ * s₀ * (20 * ST.aux_sym_5316.e + 20 * auxDef_1282 ST) :=
      w.dist_card_le_of_nnreal_lem ST.aux_sym_1681 hs'₀ (fun α ω => zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W ω α)
        (fun α ω => zmodDef_16 ST V₀ H L ω α) (aux_iff_lem_1763.1 h_step_25831).1 (aux_iff_lem_1763.1 h_step_14657).1 hn1
        (fun α => (h_step_25633 α).trans hn3)
    have h_step_49616 : ∀ B : aux_sym_788, B.Is W → -(∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1) +
        Fintype.card σ * s₀ * (400 * ST.aux_sym_5316.e * sc.T ^ 2)) ≤ aux_sym_6129 h_step_39580 (B.aux_sym_191 w.A.toAuxStruct53) :=
      fun B hB => card_sum_le_of_log_lem ST hσ hs hs₀ hq hz _ (aux_iff_lem_1763.1 h_step_25831).1 W B hB
    have h_step_2350 : aux_sym_2804 ((aux_sym_1384 ⊞₂ h_step_39580) ⊞₂ m Z) ≤ 10 * s₀ * √(Fintype.card σ * z) :=
      card_le_of_log_nnreal_lem ST h_step_26655 hf hP hσ hs hs₀ h_step_55897 hq hz (fun α ω => U ω α) h_step_55110
        (fun α ω => zmodDef_116 (fun _ => ST.h) ST.D aux_sym_3093 W ω α) h_step_25831 Z (aux_sym_1069.aux_sym_9113 hZU)
    have key := le_of_dist_nnreal_lem_8 hI P m (aux_sym_2680 s') (aux_sym_1350 hs'₀) (fun E hE => aux_lem_32886 s' hE) aux_sym_7616 h_step_51467 h_step_34274
      Z G Y₀ U aux_sym_3093 W h_step_42526 hZU h_step_55333 h_step_4577 hW heU he₀ h_step_21259 h_step_52918 h_step_35023 h_step_48896 h_step_47883 h_step_46301 h_step_5675 h_step_11390 κ κ' h_step_457 h_step_28405 h_step_21001 h_step_27321
      h_step_44511 aux_sym_600 h_step_24658 ho ho' h_step_49616 h_step_2350
    have hB : aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) = w.nnrealFinsetDef J fun α ω => X ω α := by
      simp only [aux_sym_7616]; congr 1; funext α ω; exact congrFun (congrFun hXκ ω) α
    have hM : m (fun ω => Z ω + κ' (G ω)) = aux_sym_4646 w.A.toAuxStruct53 (fun α ω => auxDef_391 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P
        (auxDef_10241 q ST.aux_sym_2186 (fun _ => ST.h) ST.D P X U (zmodDef_67 (fun _ => ST.h) ST.D V₀ Y₀)) U V₀ ω α) s' := by
      simp only [m]; congr 1; funext α ω; simp only [Pi.add_apply, κ', auxDef_391]; ring
    have hR : (aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ s₀ • aux_sym_9505 w.A.toAuxStruct53 G = nnrealDef_171 ST s₀ G := rfl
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
    have hsum : ∑ α, s α * (integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) -
          integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1)) =
        ∑ α, s α * integralNnrealFinsetDef sc.n (S α).aux_sym_3831 (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 0) -
          ∑ α, s α * integralNnrealFinsetDef_3 sc.n (nnrealFinsetIndicatorDef_10 g (S α) (hi α) (s α) P (s α) 1) := by
      rw [← Finset.sum_sub_distrib]; congr 1; funext α; ring
    rw [hsum]
    nlinarith [key, h_step_30653]

end aux_sym_9833
