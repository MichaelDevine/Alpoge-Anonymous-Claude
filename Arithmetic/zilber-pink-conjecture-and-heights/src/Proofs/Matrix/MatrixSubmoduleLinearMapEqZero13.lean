import Proofs.Matrix.MatrixSubmoduleLinearMapEq50
import Proofs.Matrix.MatrixSubmoduleLinearMapEq34
import Proofs.Matrix.MatrixComplexTendsto4
import Proofs.Matrix.MatrixSubmodule2

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6929.AuxNs2157
open Matrix Finset Complex aux_sym_6671.L aux_sym_6671.LT aux_sym_6671.aux_sym_2639.R AuxNs6250 AuxNs5426 aux_sym_6671.E.AuxNs2752
open aux_sym_10278 (aux_sym_9701)
open aux_sym_2639 (aux_sym_251 aux_sym_6077 finrankSubmoduleLinearMapDef_2 auxDef_3471)
variable {D : AuxStruct54} {U : aux_sym_5898 D.n} {t : aux_sym_3583 D.n ℤ} {a : aux_sym_3583 D.n ℚ}
theorem aux_lem_5183 (h : a ∈ D.aux_sym_5619 U) : ∀ b ∈ aux_sym_251 D U, ad D.L ℚ a *ᵥ b = 0 :=
  (aux_sym_2810 (V := LinearMap.ker (ad D.L ℚ a).mulVecLin)).2 fun ω m b u => by
    rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_mulVec, ← aux_sym_3892.1 m, ← mulVec_mulVec, aux_eq_lem_10312, aux_iff_lem_1823.1 h b u, neg_zero, mulVec_zero]
theorem eq_zero_of_complex_lem_69 {n : ℕ} {x : aux_sym_3583 n ℂ} (h : x ∈ aux_sym_13 ⊥) : x = 0 := (aux_lem_4604 (S := ⊥)).2 (fun a m => by rw [m]; exact map_zero _) h
theorem aux_lem_33468 {n N : ℕ} {A : aux_sym_5046 n ℤ} {α : aux_sym_5046 n ℚ} (h : aux_sym_7836.aux_sym_3395 A = (N : ℚ) • α) : AuxNs5577 N (aux_sym_9701 α) := fun i j => by
  rw [show ((N : ℂ) • aux_sym_9701 α) i j = (A i j : ℂ) by simpa [aux_sym_9701, aux_sym_7836.aux_sym_3395] using congrArg (Rat.cast : ℚ → ℂ) (congrFun₂ h i j).symm]
  exact isIntegral_intCast _

set_option maxHeartbeats 800000 in
theorem aux_sym_578 (ty : finrankSubmoduleLinearMapDef_2) (el : auxDef_3471) (pl : auxDef_3310) : auxDef_4398 := by
  intro D
  have aux_sym_10256 := aux_lem_15211 aux_lem_25823 aux_lem_31058 aux_lem_6194 aux_lem_11768
  have aux_sym_5655 := aux_lem_26434 aux_lem_25823 aux_lem_31058 aux_sym_10256 (aux_lem_27623 aux_lem_25823 aux_lem_31058 aux_lem_6194)
  obtain ⟨c₀, el⟩ := el D
  obtain ⟨K, hK⟩ : ∃ K, K = ∑ i, ∑ j, (aux_sym_9261 D.L ℤ i j).natAbs := ⟨_, rfl⟩
  refine ⟨(K + 2 + 1 + 1) * c₀ + 1, fun y U t B E q e x 𝔱 δ R F gp fa tr aux_sym_638 => ?_⟩
  have h_step_23122 := gp.aux_sym_3986.1.1
  have s := aux_lem_19479 aux_sym_5655 h_step_23122
  have h := iff_of_complex_lem_116.1 fa
  obtain ⟨⟨t1, t2⟩, aux_sym_9222, aux_sym_8421⟩ := gp.aux_sym_6069
  have tt : aux_sym_7755 t ∈ aux_sym_6077 D U t := ⟨t1, aux_sym_6513 _⟩
  have tV : ∀ a ∈ aux_sym_6077 D U t, ∀ b ∈ aux_sym_251 D U ⊔ aux_sym_6077 D U t, ad D.L ℚ a *ᵥ b = 0 := fun a m =>
    sup_le (c := LinearMap.ker (ad D.L ℚ a).mulVecLin) (aux_lem_5183 m.1) fun b k => aux_sym_8421 a m b k.2
  have h_step_50721 : ∀ a ∈ aux_sym_251 D U ⊔ aux_sym_6077 D U t, ∀ b ∈ aux_sym_251 D U ⊔ aux_sym_6077 D U t, ad D.L ℚ a *ᵥ b ∈ aux_sym_251 D U := fun a m b k => by
    obtain ⟨a, a1, a', a2, rfl⟩ := Submodule.mem_sup.1 m
    rw [aux_sym_5935, add_mulVec, tV a' a2 b k, add_zero]
    obtain ⟨b, aux_sym_8407, b', aux_sym_6691, rfl⟩ := Submodule.mem_sup.1 k
    rw [mulVec_add, aux_eq_lem_10312 a b', aux_lem_5183 aux_sym_6691.1 a a1, neg_zero, add_zero]
    exact (aux_lem_12019 h_step_23122.1).2.1 a a1 b aux_sym_8407
  have h_step_33348 : aux_sym_6077 D U t ≤ 𝔱 := fun a m => tr.tor.2.1 ▸ aux_iff_lem_1823.2 fun b k => by rw [aux_eq_lem_10312, tV a m b (tr.sub.2 k), neg_zero]
  have aux_sym_10496 : ad D.L ℝ y *ᵥ aux_sym_8218 (aux_sym_7755 t) = 0 := t2 _ t1 (aux_sym_6513 _)
  have aux_sym_2003 := fun e fa => (ty D U y gp.aux_sym_3986.1).2 e (aux_sym_251 D U ⊔ aux_sym_6077 D U t) x 𝔱 fa ⟨h_step_23122.1.1, fun a m b k => Submodule.mem_sup_left (h_step_50721 a m b k), by
    obtain ⟨a, a1, a2⟩ := (aux_sym_10256 D U y h_step_23122.1).2.2.1
    rw [aux_eq_lem_6613, ← add_sub_cancel a y]
    refine Submodule.add_mem_sup (aux_sym_2070.2 aux_le_lem_5559 a1) (aux_eq_lem_7561.ge ⟨a2, aux_lem_33201.2 fun φ => ?_⟩)
    rw [LinearMap.mem_ker, mulVecLin_apply, aux_eq_lem_10312, ← aux_eq_lem_3564, aux_sym_6328, sub_mulVec, aux_sym_10496, aux_iff_lem_1689.1 (aux_sym_7515 t1) a a1, sub_zero,
      neg_eq_zero]
    exact funext fun _ => map_zero φ⟩ (fun a m b k => h_step_50721 a m b (Submodule.mem_sup_left k))
    ⟨tr.sub.1.1, aux_sym_2070.2 le_sup_left tr.sub.1.2⟩ tr.tor.1 tr.tor.2.1 tr.sub.2
  obtain ⟨aux_sym_8663, ε, σ, μ, ν, h_step_49238, h_step_35845, h_step_31865, h_step_24388, hμ, sl, aux_sym_5277, h_step_53381, h_step_55506, aux_sym_3558, kind⟩ := aux_sym_2003 e fa
  have h_step_15069 : ∀ a ∈ aux_sym_13 𝔱, ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_sym_1028 D.L a b ∈ aux_sym_13 (aux_sym_251 D U) :=
    aux_mem_lem_556 fun a m b k => h_step_50721 a (tr.sub.2 m) b (Submodule.mem_sup_left k)
  have aux_sym_4347 : ∀ a ∈ aux_sym_13 (aux_sym_6077 D U t), ∀ b ∈ aux_sym_13 (aux_sym_251 D U), aux_sym_1028 D.L a b = 0 := fun a m b k =>
    eq_zero_of_complex_lem_69 (aux_mem_lem_556 (V := aux_sym_6077 D U t) (W' := ⊥) (fun a m => aux_lem_5183 m.1) a m b k)
  have h_step_21222 : ∀ P : Submodule ℂ (aux_sym_5046 D.n ℂ), (∀ ω ∈ W.auxDef_2239 D, aux_sym_9701 ω ∈ P) → ε ∈ P := fun P k =>
    Submodule.span_le.2 (by rintro _ ⟨ω, m, rfl⟩; exact k ω m) h_step_31865
  have h_step_4341 : ε ∈ aux_sym_5619 D.L ℂ := fun a => h_step_21222 (LinearMap.eqLocus (LinearMap.mulRight ℂ _) (LinearMap.mulLeft ℂ _)) fun ω m =>
    (aux_lem_4604 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (aux_sym_9701 ω) ∘ₗ aux_sym_5248 D.L ℂ) (LinearMap.mulRight ℂ (aux_sym_9701 ω) ∘ₗ aux_sym_5248 D.L ℂ))).2
      (fun b _ => by
        change aux_sym_9701 ω * ad D.L ℂ (aux_sym_5937 _ b) = ad D.L ℂ (aux_sym_5937 _ b) * aux_sym_9701 ω
        rw [aux_sym_10566]; exact (aux_eq_lem_11993 _ _).symm.trans ((congrArg aux_sym_9701 (m b)).trans (aux_eq_lem_11993 _ _))) (aux_lem_3956.2 fun _ => trivial)
  have h_step_18298 : ∀ a b, aux_sym_1028 D.L a (ε *ᵥ b) = ε *ᵥ aux_sym_1028 D.L a b := fun a b => by rw [aux_sym_1028, aux_sym_1028, mulVec_mulVec, mulVec_mulVec, h_step_4341]
  have h_step_17793 : ∀ V : aux_sym_5898 D.n, (∀ ω ∈ W.auxDef_2239 D, ∀ a ∈ V, ω *ᵥ a ∈ V) → ∀ a ∈ aux_sym_13 V, ε *ᵥ a ∈ aux_sym_13 V := fun V k a m =>
    h_step_21222 ((aux_sym_13 V).comap ((mulVecBilin ℂ ℂ).flip a)) fun ω o => aux_lem_7480 (fun b u => eq_of_matrix_lem_336 ω b ▸ aux_lem_15541 (k ω o b u)) a m
  have h_step_9843 : ∀ a ∈ aux_sym_13 𝔱, ε *ᵥ a ∈ aux_sym_13 𝔱 := fun a m => aux_sym_5924 R fun b k => by rw [h_step_18298, aux_sym_1028, (R.aux_sym_7358 b k).1 a m, mulVec_zero]
  have h_step_49414 := h_step_17793 _ fun ω o => aux_mem_lem_2557 (U := U) (aux_sym_3892.2 o)
  have aux_sym_3994 := aux_decl_110 R h.id fun a m => h.aux_lem_290 s (h_step_15069 a m)
  obtain ⟨i, hi⟩ : ∃ i, e *ᵥ R.z i = R.z i := by_contra fun d => by
    have k : ∀ b, e *ᵥ b ∈ aux_sym_13 𝔱 := fun b => by
      rw [← sub_add_cancel b (∑ j, R.π j *ᵥ b), mulVec_add, mulVec_sum]
      refine add_mem (aux_sym_5924 R fun a m => by rw [← h.aux_lem_290 s (h_step_15069 a m), aux_sym_1028, (R.aux_sym_7358 a m).1 _ (R.dec b).1, mulVec_zero])
        (sum_mem fun j _ => ?_)
      obtain ⟨r, k⟩ := aux_sym_874 R j b
      rw [← k, mulVec_smul, (aux_sym_3994 j).resolve_left fun k => d ⟨j, k⟩, smul_zero]
      exact zero_mem _
    obtain ⟨a, a1, a0⟩ := h.ex
    exact a0 (h.aux_eq_zero_lem_871 s a1 fun b m => (R.aux_sym_7358 _ (m ▸ k b)).1 _ (a1 ▸ k a))
  have aux_sym_2110 : ∀ τ : ℂ ≃+* ℂ, e *ᵥ τ ∘ R.z i = τ ∘ R.z i → e.map τ = e := fun τ k => by_contra fun d => (R.aux_sym_3763 i).1 (by
    rw [← hi, aux_eq_lem_12904, mulVec_mulVec, h.aux_sym_8686 s (h.map τ fun τ _ => aux_mem_lem_1145 τ) (Ne.symm d), zero_mulVec, ← aux_eq_lem_12904, hi] at k
    exact funext fun j => (map_eq_zero τ).1 (congrFun k j).symm)
  have h_step_40978 : μ ∈ aux_sym_13 𝔱 := hμ ▸ h_step_9843 _ (aux_mem_lem_1145 σ (Submodule.smul_mem _ _ (aux_sym_3800 tr.tor.1.2.2)))
  have h_step_7809 : ε *ᵥ μ = μ := by rw [hμ, mulVec_mulVec, h_step_49238]
  refine ⟨⟨fun a m => aux_sym_4537 fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec]; exact (h.aux_lem_290 s (h_step_15069 a m) _).symm,
    fun i j hi d d' => ?_, le_trans (by omega) aux_sym_8663⟩, fun a b => have := aux_sym_638.pt.2.2.1; AuxNs5499.aux_sym_1778 fun τ aux_sym_4870 => congrFun₂ (aux_sym_2110 τ (by
      rwa [show τ ∘ R.z i = R.z i from funext fun j => aux_sym_4870 _ ((aux_sym_638.pr i).2.2.2.1 j)])) a b, aux_sym_2110 starRingAut ?_, ε, μ, ?_⟩
  · by_cases m : aux_sym_1028 D.L (R.z i) (R.z j) ∈ aux_sym_13 𝔱
    · refine by_contra fun z => d' (R.inj _ _ fun a k => ?_)
      have := (R.aux_sym_7358 a k).1 _ m
      rw [aux_sym_1028, aux_sym_211, ((R.aux_sym_7358 a k).2 i).1, ((R.aux_sym_7358 a k).2 j).1, aux_sym_8511, smul_mulVec, mulVec_smul, ← add_smul, smul_eq_zero] at this
      rw [((R.aux_sym_7358 a k).2 i).2, eq_neg_iff_add_eq_zero, add_comm]
      exact this.resolve_right fun o => z (by rw [o, mulVec_zero])
    · exact sl _ _ _ (by rw [← hi, mulVec_mulVec, h_step_35845]) (fun a k => ⟨⟨_, Module.End.mem_eigenspace_iff.2 ((R.aux_sym_7358 a k).2 i).1⟩, _,
        Module.End.mem_eigenspace_iff.2 ((R.aux_sym_7358 a k).2 j).1⟩) (aux_sym_10039 R i) rfl m
  · obtain ⟨r, k⟩ := aux_sym_874 R (R.aux_sym_6568 i) (starRingAut ∘ R.z i)
    rw [← (aux_sym_638.pr i).2.2.2.2.1, show (R.π i).map star *ᵥ _ = _ from (aux_eq_lem_12904 starRingAut _ _).symm, (R.aux_sym_3763 i).2.1] at k
    rw [← k, mulVec_smul, (aux_sym_3994 _).resolve_right fun o => (R.aux_sym_3763 i).1 ?_]
    have := h.aux_sym_47 s (h_step_15069 _ (R.co i).1) hi
    rw [show e *ᵥ ad D.L ℂ _ *ᵥ _ = _ from h.aux_lem_290 s (s.sub _ (hi ▸ h.le _)) _, o, aux_sym_1028, aux_sym_1028, aux_sym_1028, mulVec_zero, aux_eq_zero_lem_1359, zero_mulVec,
      ((R.aux_sym_7358 _ (R.co i).1).2 i).1, aux_decl_67] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  suffices ∃ (w : GL (Fin D.n) ℂ) (q' : ℕ), q' ≤ _ ∧ μ - e *ᵥ μ ∈ aux_sym_13 (aux_sym_6077 D U t) ∧ w ∈ G D.L ℂ ∧ (∀ b, e *ᵥ b = b → w.1 *ᵥ b = b) ∧
      (∀ a ∈ aux_sym_13 𝔱, w.1 *ᵥ a = a) ∧ 0 < q' ∧ AuxNs5577 q' w.1 ∧ AuxNs5577 q' w⁻¹.1 ∧ (∀ σ : ℂ ≃+* ℂ, e.map σ = e → w.1.map σ = w.1) ∧
      (∀ k ∈ G D.L ℂ, k ∈ aux_decl_411 {e} → (∀ a ∈ aux_sym_13 (aux_sym_6077 D U t), k ∈ aux_decl_371 a) → w.1 * k.1 = k.1 * w.1) ∧
      ∀ v, w.1 *ᵥ v = v → ε *ᵥ v = v → ∀ b, e *ᵥ b = b → e *ᵥ aux_sym_1028 D.L v b = aux_sym_1028 D.L v b by
    obtain ⟨w, q', a1, a2, a3, aux_sym_6438, aux_sym_6135, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, h_step_28555, h_step_54587⟩ := this
    refine ⟨w, q', a1, ⟨h_step_49238, h_step_35845, h_step_4341, fun ω m => ?_⟩, ⟨h_step_40978, h_step_7809, of_complex_lem_577 ?_, fun z => ?_, a2, h_step_33348⟩, a3,
      aux_sym_4537 fun j => (mulVec_mulVec _ _ _).symm.trans (aux_sym_6438 _ (h.aux_sym_2758 _)), fun a m => ⟨aux_sym_6135 a m, ?_⟩, aux_sym_1912, a7, aux_sym_10581, aux_sym_6807, fun k g =>
        ⟨fun p p' => aux_iff_lem_443.2 fun _ m => m ▸ h_step_28555 k g p p', fun a a0 aux_sym_10896 p => aux_iff_lem_443.2 fun _ m => m ▸ aux_sym_4537 fun j => s.ext fun b => ?_⟩⟩
    · exact (Submodule.mem_span_singleton.1 ((Submodule.span_le (p := (Submodule.span ℂ {ε}).comap (LinearMap.mulLeft ℂ ε))).2 (by
        rintro _ ⟨ω, m, rfl⟩; exact Submodule.mem_span_singleton.2 ((h_step_24388 ω m).imp fun _ => Eq.symm)) (submodule_complex_mem_lem_8 m))).imp fun _ => Eq.symm
    · have : ad D.L ℂ (σ ∘ (-I • aux_sym_135 x)) = σ.mapMatrix (-I • ad D.L ℂ (aux_sym_135 x)) := by
        rw [← aux_sym_8511]; exact ext fun i j => by simp [ad, Matrix.sum_apply]
      rw [hμ, aux_lem_11524 h_step_4341, Commute.mul_pow (h_step_4341 _), this, ← map_pow, smul_pow, complex_eq_lem_155 (aux_sym_10142 tr.tor.1.1), pow_three ε, h_step_49238, h_step_49238,
        neg_pow, I_pow_three]
      norm_num
    · obtain ⟨v, ⟨⟨v, rfl⟩, v2⟩, v0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (mt Submodule.finrank_eq_zero.2 ((Nat.zero_le _).trans_lt aux_sym_3558).ne')
      have := (h.aux_sym_47 s (h_step_15069 μ h_step_40978) (h.aux_sym_2758 v)).symm.trans (Module.End.mem_eigenspace_iff.1 v2)
      rw [z, aux_sym_1028, aux_eq_zero_lem_1359, zero_mulVec, one_smul] at this
      exact v0 this.symm
    · change w⁻¹.1 *ᵥ a = a
      nth_rw 1 [← aux_sym_6135 a m]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have aux_sym_4428 : ∀ k ∈ G D.L ℂ, k ∈ aux_decl_411 {w.1} ⊓ aux_decl_371 a → ∀ b, e *ᵥ k.1 *ᵥ e *ᵥ b = k.1 *ᵥ e *ᵥ b := fun k g p =>
      aux_decl_445 h s g a0 aux_sym_10896 p.2.1 fun x => h_step_54587 _ (by rw [mulVec_mulVec, aux_iff_lem_443.1 p.1 _ rfl, ← mulVec_mulVec, aux_sym_6438 _ (h.aux_sym_2758 _)]) (by
        rw [mulVec_mulVec, aux_iff_lem_443.1 g.2 _ h_step_4341, ← mulVec_mulVec, mulVec_mulVec x, h_step_35845])
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← aux_sym_4428 k g p, h.aux_sym_6198, h.aux_sym_6198, aux_sym_369 g, aux_sym_369 g, h.aux_sym_6198, aux_sym_4428 _ (inv_mem g) (inv_mem p)]
  rcases kind with ⟨⟨μ, rfl⟩, ev⟩ | ⟨ev, aux_sym_6830⟩
  · obtain ⟨c', h_step_1839⟩ := aux_lem_22432 R aux_sym_5277 h_step_55506
    obtain ⟨g, hg⟩ := tor pl aux_sym_638 dvd_rfl aux_sym_638.pt.2.1 aux_sym_5277 h_step_1839
    obtain ⟨co, f1, ⟨w, g1, e1, h_step_44587⟩, ⟨⟨k, hk⟩, -⟩, -⟩ := hg (-1) (by norm_num)
    rw [inv_neg_one, ← e1] at h_step_44587
    rw [← e1] at co f1 hk
    have ww : ∀ a, w.1 *ᵥ w.1 *ᵥ a = a := fun a => by
      nth_rw 1 [← h_step_44587]
      rw [mulVec_mulVec, w.inv_mul, one_mulVec]
    have h_step_25507 : ∀ b, w.1 *ᵥ b = b ↔ ∃ u v, u + v = b ∧ e *ᵥ u = u ∧ ∀ a, aux_sym_1028 D.L (e *ᵥ a) v = 0 := fun b => by
      refine Iff.trans ?_ ((SetLike.ext_iff.1 ev b).trans (Submodule.mem_sup.trans ⟨fun ⟨_, ⟨u, rfl⟩, v, m, k⟩ =>
        ⟨_, v, k, h.aux_sym_2758 u, fun a => (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 m _) ⟨a, rfl⟩⟩, fun ⟨u, v, k, p, m⟩ =>
        ⟨u, ⟨u, p⟩, v, (Submodule.mem_iInf _).2 fun _ => (Submodule.mem_iInf _).2 fun ⟨a, o⟩ => o ▸ m a, k⟩⟩))
      refine ⟨fun p => ?_, fun m => iSup_le (a := LinearMap.eqLocus w.1.mulVecLin LinearMap.id) (fun i v m => (co (2 * i) v
        (aux_iff_lem_1556.2 (by push_cast; exact Module.End.mem_eigenspace_iff.1 m))).trans (by
          rw [(even_two_mul i).neg_one_zpow]; exact one_smul _ _)) m⟩
      rw [← Submodule.smul_mem_iff _ (two_ne_zero' ℂ), two_smul]
      nth_rw 2 [← p]
      refine (Submodule.mem_comap (f := LinearMap.id + w.1.mulVecLin) (x := b)).1 (h_step_55506.ge.trans (iSup_le fun i v m => ?_) (Submodule.mem_top (x := b)))
      rw [Submodule.mem_comap, LinearMap.add_apply, LinearMap.id_apply, mulVecLin_apply, co i v m]
      rcases i.even_or_odd' with ⟨j, rfl | rfl⟩
      · exact Submodule.mem_iSup_of_mem j (by push_cast at m; exact add_mem m (Submodule.smul_mem _ _ m))
      · rw [(odd_two_mul_add_one j).neg_one_zpow, neg_one_smul, add_neg_cancel]; exact zero_mem _
    have aux_sym_1070 : ∀ f : aux_sym_3583 D.n ℂ →+ aux_sym_3583 D.n ℂ, Function.Surjective f → (∀ a, f (e *ᵥ a) = e *ᵥ f a) →
        (∀ a b, f (aux_sym_1028 D.L a b) = aux_sym_1028 D.L (f a) (f b)) → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ f b = f b := fun f o p r b m => by
      obtain ⟨u, v, rfl, k, k'⟩ := (h_step_25507 b).1 m
      exact (h_step_25507 _).2 ⟨_, _, (map_add f u v).symm, by rw [← p, k], o.forall.2 fun a => by rw [← p, ← r, k', map_zero]⟩
    have aux_sym_6198 : ∀ a b, aux_decl_12 D.L (w.1 *ᵥ a) b = aux_decl_12 D.L a (w.1 *ᵥ b) := fun a b => h_step_44587 ▸ aux_sym_369 g1 a b
    have h_step_18773 : ∀ σ : ℂ ≃+* ℂ, e.map σ = e → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ σ ∘ b = σ ∘ b := fun σ m =>
      aux_sym_1070 (σ.toAddMonoidHom.compLeft _) (of_complex_lem_519 σ fun a => ⟨a, rfl⟩) (fun a => (aux_eq_lem_12904 σ e a).trans (by rw [m]; rfl)) fun a b =>
        (aux_eq_lem_12904 σ _ b).trans (congrArg (· *ᵥ _) (ext fun i j => by simp [ad, Matrix.sum_apply]))
    have aux_sym_8905 : ∀ k ∈ G D.L ℂ, k ∈ aux_decl_411 {e} → ∀ b, w.1 *ᵥ b = b → w.1 *ᵥ k.1 *ᵥ b = k.1 *ᵥ b := fun k g p =>
      aux_sym_1070 k.1.mulVecLin.toAddMonoidHom (fun a => ⟨k⁻¹.1 *ᵥ a, (mulVec_mulVec a k.1 k⁻¹.1).trans (by rw [k.mul_inv, one_mulVec])⟩)
        (fun a => (mulVec_mulVec a k.1 e).trans (by rw [← aux_iff_lem_443.1 p e rfl, ← mulVec_mulVec]; rfl)) (aux_sym_10576.aux_sym_1028 (show aux_sym_10576 D.L k.1 from g.1.1))
    have aux_sym_2275 : AuxNs5577 q w.1 := fun a b => by
      rw [hk, smul_add, smul_sum, Matrix.add_apply, Matrix.sum_apply]
      refine IsIntegral.add (by
        rw [Matrix.smul_apply, one_apply]; split_ifs <;> simp [isIntegral_natCast, isIntegral_zero]) (IsIntegral.sum _ fun j _ => ?_)
      rw [smul_comm]
      refine (IsIntegral.sub ?_ isIntegral_one).mul ((aux_sym_638.pr j).2.1 a b)
      rcases (k j).even_or_odd with o | o <;> rw [o.neg_one_zpow]
      exacts [isIntegral_one, isIntegral_one.neg]
    refine ⟨w, q, (by omega : q ≤ B + q + 2).trans (Nat.le_self_pow (by omega) _), (sub_eq_zero.2 (h.aux_sym_2758 μ).symm).symm ▸ zero_mem _,
      g1, fun b m => (h_step_25507 b).2 ⟨b, 0, add_zero b, m, fun _ => mulVec_zero _⟩, f1, aux_sym_638.pt.2.1, aux_sym_2275, h_step_44587.symm ▸ aux_sym_2275, fun σ m =>
        aux_sym_4537 fun j => of_complex_lem_519 σ (P := fun a => w.1.map σ *ᵥ a = w.1 *ᵥ a) (fun a => (aux_eq_lem_12904 σ _ a).symm.trans (eq_of_complex_lem_161 s ww aux_sym_6198
          (f := σ.toAddMonoidHom.compLeft _) (f' := (σ.symm ∘ ·)) (fun a b k => ?_) (h_step_18773 σ m) (h_step_18773 σ.symm ?_) a).symm) _,
      fun k g p _ => aux_sym_4537 fun j => by
        rw [← mulVec_mulVec, ← mulVec_mulVec]
        exact eq_of_complex_lem_161 s ww aux_sym_6198 (f := k.1.mulVecLin.toAddMonoidHom) (fun a b => (aux_sym_369 g a b).trans) (aux_sym_8905 k g p)
          (aux_sym_8905 _ (inv_mem g) (inv_mem p)) _, fun v m _ b k => ?_⟩
    · have := eq_of_complex_lem_1067 (L := D.L) σ a (σ.symm ∘ b)
      rwa [k, map_zero, show σ ∘ σ.symm ∘ b = b from funext fun _ => σ.apply_symm_apply _] at this
    · exact ext fun a b => σ.symm_apply_eq.2 (congrFun₂ m a b).symm
    · obtain ⟨u, v, rfl, p, p'⟩ := (h_step_25507 v).1 m
      rw [aux_sym_1028, aux_sym_5935, add_mulVec, aux_eq_lem_10312 v, show ad D.L ℂ b *ᵥ v = 0 from k ▸ p' b, neg_zero, add_zero]
      exact h.aux_sym_407 u (p ▸ h.le u) b k
  have one : ∀ a ∈ aux_sym_13 (aux_sym_251 D U), e *ᵥ ε *ᵥ a = ε *ᵥ a := fun a m => by
    obtain ⟨T, -, T1, aux_sym_1183⟩ := s.aux_decl_456
    refine (sum_eq_single e (fun e' m' d => by_contra fun z => ?_) fun d => (d ((T1 e).2 h)).elim).symm.trans (aux_sym_1183 _ (h_step_49414 a m))
    have h' := (T1 e').1 m'
    obtain ⟨r, r1, r2⟩ := h'.aux_sym_5619 s (aux_sym_3892.2 h_step_4341) h_step_49414
    have aux_sym_1252 : ε * e' = e' := by
      have := congrArg (· * ε) r2
      simp only [mul_assoc, h_step_49238, smul_mul_assoc] at this
      rw [r1, ← smul_left_injective ℂ (fun o => z (by rw [mulVec_mulVec, o, zero_mulVec])) ((one_smul _ _).trans this), one_smul]
    have k := Submodule.finrank_sup_add_finrank_inf_eq (LinearMap.range e.mulVecLin ⊓ aux_sym_13 𝔱) (LinearMap.range e'.mulVecLin ⊓ aux_sym_13 𝔱)
    have le : ∀ e, ε * e = e → LinearMap.range (mulVecLin e) ⊓ aux_sym_13 𝔱 ≤ (aux_sym_13 𝔱).map ε.mulVecLin := fun e p _ ⟨⟨v, o⟩, m⟩ =>
      ⟨_, m, o ▸ (mulVec_mulVec v ε e).trans (by rw [p]; rfl)⟩
    rw [(Submodule.eq_bot_iff (LinearMap.range e.mulVecLin ⊓ aux_sym_13 𝔱 ⊓ (LinearMap.range e'.mulVecLin ⊓ aux_sym_13 𝔱))).2
      fun _ ⟨⟨⟨v, o⟩, _⟩, ⟨v', o'⟩, _⟩ => by
      rw [← o', mulVecLin_apply, ← h'.aux_sym_2758, show e' *ᵥ v' = e *ᵥ v from o'.trans o.symm, mulVec_mulVec, h'.aux_sym_8686 s h d, zero_mulVec],
      finrank_bot] at k
    have := Submodule.finrank_mono (sup_le (le e h_step_35845) (le e' aux_sym_1252))
    have := (aux_sym_2003 e' (iff_of_complex_lem_116.2 h')).1
    omega
  have aux_sym_549 : ∀ a ∈ aux_sym_13 𝔱, ε *ᵥ a = a → (∀ b, e *ᵥ b = b → aux_sym_1028 D.L a b = 0) → a ∈ aux_sym_13 (aux_sym_6077 D U t) := fun a m p k => by
    obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 ((aux_lem_4604 (S := aux_sym_13 (aux_sym_251 D U) ⊔ aux_sym_13 (aux_sym_6077 D U t))).2 (fun a m => by
      obtain ⟨u, u1, v, v1, rfl⟩ := Submodule.mem_sup.1 (tr.sub.2 m)
      exact map_add (aux_sym_5937 _) u v ▸ Submodule.add_mem_sup (aux_lem_15541 u1) (aux_lem_15541 v1)) m)
    have v2 := h_step_17793 (aux_sym_6077 D U t) (fun ω o a m => ⟨aux_iff_lem_1823.2 fun b k => by
      rw [mulVec_mulVec, ← o, ← mulVec_mulVec, aux_iff_lem_1823.1 m.1 b k, mulVec_zero], (mulVec_mulVec a (ad D.L ℚ (aux_sym_7755 t)) ω).trans (by
      rw [← o, ← mulVec_mulVec, show ad D.L ℚ (aux_sym_7755 t) *ᵥ a = 0 from m.2, mulVec_zero])⟩) v v1
    rw [← p, mulVec_add] at k ⊢
    rwa [h.aux_eq_zero_lem_871 s (one u u1) fun b o => by
      have := k b o
      rw [aux_sym_1028, aux_sym_5935, add_mulVec, show _ *ᵥ b = 0 from aux_sym_4347 _ v2 b (o ▸ h.le b), add_zero] at this
      rw [aux_sym_1028, aux_eq_lem_10312, this, neg_zero], zero_add]
  obtain ⟨α, N, hN, hm, ⟨aux_sym_3759, d0, A, A', hA, hA'⟩, aux_sym_10368, aux_sym_4494⟩ := (el y h_step_23122.1.1 t (K * B ^ 2) aux_sym_10496).2 (by
    simp only [dotProduct, mulVec, mul_sum, hK, Nat.cast_mul, Nat.cast_sum, sum_mul, Nat.cast_pow, Int.natCast_natAbs]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [mul_left_comm, abs_mul, abs_mul, sq]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (aux_sym_9222 i) (aux_sym_9222 j) (abs_nonneg _) (by positivity)) (abs_nonneg _))
  have aux_sym_1850 : aux_sym_9701 α * aux_sym_9701 α⁻¹ = 1 := by rw [← aux_eq_lem_11993, mul_nonsing_inv _ d0.isUnit, aux_lem_13646]
  have hh : aux_sym_10576 D.L (aux_sym_9701 α) := fun a => (aux_lem_4604 (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (aux_sym_9701 α) ∘ₗ aux_sym_5248 D.L ℂ)
    (LinearMap.mulRight ℂ (aux_sym_9701 α) ∘ₗ aux_sym_5248 D.L ℂ ∘ₗ (aux_sym_9701 α).mulVecLin))).2 (fun b _ => by
      change aux_sym_9701 α * ad D.L ℂ (aux_sym_5937 _ b) = ad D.L ℂ (aux_sym_9701 α *ᵥ aux_sym_5937 _ b) * aux_sym_9701 α
      rw [eq_of_matrix_lem_336, aux_sym_10566, aux_sym_10566]; exact (aux_eq_lem_11993 _ _).symm.trans ((congrArg aux_sym_9701 (hm.1 b)).trans (aux_eq_lem_11993 _ _))) (aux_lem_3956.2 fun _ => trivial)
  have cα : ∀ k, k * ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 t)) = ad D.L ℂ (aux_sym_5937 _ (aux_sym_7755 t)) * k → k * aux_sym_9701 α = aux_sym_9701 α * k := fun k p =>
    Algebra.adjoin_le (S := (Subalgebra.centralizer ℚ {k}).comap (Algebra.ofId ℚ ℂ).mapMatrix) (by
      rintro _ rfl _ rfl; rwa [aux_sym_10566] at p) aux_sym_10368 k rfl
  have m1 : aux_sym_9701 (α - 1) = aux_sym_9701 α - 1 := aux_lem_13646 ▸ Matrix.map_sub _ Rat.cast_sub _ _
  have f1 : ∀ b, aux_sym_1028 D.L (aux_sym_5937 _ (aux_sym_7755 t)) b = 0 → aux_sym_9701 α *ᵥ b = b := fun b p => by
    have := eq_zero_of_matrix_lem_35 (B := α - 1) (fun b o => by rw [sub_mulVec, (aux_sym_4494 b).2 o, one_mulVec, sub_self]) 
      ((congrArg (· *ᵥ b) (aux_sym_10566 (aux_sym_7755 t))).symm.trans p)
    rwa [m1, sub_mulVec, one_mulVec, sub_eq_zero] at this
  refine ⟨⟨_, _, aux_sym_1850, mul_eq_one_comm.1 aux_sym_1850⟩, N, hN.trans ((AuxNs2578.aux_sym_32 (AuxNs2578.aux_le_lem_4116 (a := K + 2) (b := 1) (by omega) (pow_add (B + q + 2) K 2 ▸
    Nat.mul_le_mul (AuxNs2578.aux_sym_1813 (by omega) K) (Nat.pow_le_pow_left (by omega) 2)) (by rw [pow_one]; omega)) _).trans
      (Nat.pow_le_pow_right (by omega) (Nat.le_succ _))), aux_sym_549 _ (sub_mem h_step_40978 (aux_sym_5924 R fun a m => by
        rw [← h.aux_lem_290 s (h_step_15069 a m), aux_sym_1028, (R.aux_sym_7358 a m).1 μ h_step_40978, mulVec_zero])) (by rw [mulVec_sub, h_step_7809, mulVec_mulVec, h_step_35845]) fun b p => by
      rw [aux_sym_1028, aux_sym_6328, sub_mulVec]; exact sub_eq_zero.2 (h.aux_sym_47 s (h_step_15069 μ h_step_40978) p), ⟨⟨hh, hh.aux_decl_130 aux_sym_1850⟩, aux_iff_lem_443.2 fun k p => cα k (p _)⟩,
    fun b p => f1 b (aux_sym_4347 _ (aux_lem_15541 tt) b (p ▸ h.le b)), fun a m => f1 a ((R.aux_sym_7358 _ (aux_lem_15541 (h_step_33348 tt))).1 a m), aux_sym_3759, aux_lem_33468 hA, aux_lem_33468 hA',
    fun σ _ => eq_of_matrix_lem_406 σ α, fun k g _ p => (cα _ (by
      have : k.1 *ᵥ _ = _ := (p _ (aux_lem_15541 tt)).1
      rw [show aux_sym_10576 D.L k.1 from g.1.1, this])).symm, fun v p p' b k => ?_⟩
  have h_step_12824 := aux_sym_549 ν aux_sym_5277 h_step_53381 fun b o => by
    obtain ⟨v, m, r⟩ := ev.ge (Submodule.mem_sup_left ⟨b, o⟩)
    rw [← show ε *ᵥ v = b from r, h_step_18298, show aux_sym_1028 D.L ν v = _ from Module.End.mem_eigenspace_iff.1 m, zero_smul, mulVec_zero]
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨a, m, rfl⟩, r⟩ := Submodule.mem_sup.1 (ev.le ⟨v, Module.End.mem_eigenspace_iff.2
    ((aux_lem_9387 (S := ⊥) (fun a m => (congrArg (· *ᵥ v) (aux_sym_10566 a)).trans (eq_zero_of_matrix_lem_35 (A := α - 1) (fun b o => aux_sym_8421 a m b ((aux_sym_4494 b).1 (by
      rwa [sub_mulVec, one_mulVec, sub_eq_zero] at o))) (by rw [m1, sub_mulVec, one_mulVec]; exact sub_eq_zero.2 p))) ν h_step_12824).trans
        (zero_smul _ _).symm), p'⟩)
  exact h.aux_sym_9307 s (fun z o => by rw [← r, aux_sym_1028, aux_sym_5935, add_mulVec]; exact add_mem (s.sub _ (h.le u) z o) (h_step_15069 _ (h_step_9843 a m) z o)) k

end aux_sym_6671.aux_sym_6929.AuxNs2157
