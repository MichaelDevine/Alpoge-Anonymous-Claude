import Proofs.Complex.RingHomComplex2

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open Module AuxNs6291 AuxNs5946 AuxNs6225 RingHomComplexNs2
open AuxNs6225.aux_sym_170 (aux_sym_7835)
open scoped Classical

namespace AuxNs3149

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem ne_zero_of_finset_lem_38 (hM : GaloisFinrankAlgHomStruct L τ) (S : Finset Ω) : AuxNs1717 fun b : aux_sym_3292 L τ => ∀ a ∈ S, a ≠ 0 → b.1 a = 1 := by
  refine Finset.induction_on S ⟨1, one_ne_zero, fun b _ a ha _ => by simp at ha⟩ fun c S _ ih => ?_
  have hc : AuxNs1717 fun b : aux_sym_3292 L τ => c ≠ 0 → b.1 c = 1 := by
    by_cases h : c = 0
    · exact ⟨1, one_ne_zero, fun _ _ h' => absurd h h'⟩
    · exact ⟨c, h, fun _ hb _ => hb⟩
  obtain ⟨w, hw, hw'⟩ := hM.both _ _ hc ih
  exact ⟨w, hw, fun b hb => (Finset.forall_mem_insert _ _ _).2 (hw' b hb)⟩

theorem log_lem_20 (hM : GaloisFinrankAlgHomStruct L τ) {I : Type} [Finite I] (s : I → Ω) :
    AuxNs46 fun b : aux_sym_3292 L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := by
  have := Fintype.ofFinite I
  have mem : ∀ i, s i ∈ Finset.univ.image s := fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨N, -, hN, -⟩ := hM.level ⟨⊥, inferInstance⟩ (Finset.univ.image s)
  refine ⟨⟨N, fun b b' h => congrArg Real.log (iSup_congr fun i => by rw [h _ (hN _ (mem i))])⟩, ?_⟩
  obtain ⟨w, hw, hw'⟩ := ne_zero_of_finset_lem_38 hM (Finset.univ.image s)
  refine ⟨w, hw, fun b hb => ?_⟩
  show Real.log _ = 0
  rcases isEmpty_or_nonempty I with h | h
  · simp
  · obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite (f := fun i => (b.1 (s i) : ℝ))
    rw [← hi]
    by_cases h0 : s i = 0
    · simp [h0]
    · simp [hw' b hb _ (mem i) h0]

theorem aux_lem_9735 (hM : GaloisFinrankAlgHomStruct L τ) {I J : Type} [Finite I] [Finite J] (s : I → Ω) (t : J → Ω) {c : ℝ} (hc : 0 < c)
    (f : aux_sym_3292 L τ → ℝ) (e : ∀ b, c * f b = Real.log (⨆ i, (b.1 (s i) : ℝ)) - Real.log (⨆ i, (b.1 (t i) : ℝ)))
    (h : 0 ≤ aux_sym_181 f) : aux_decl_389 L τ t ≤ aux_decl_389 L τ s := by
  have sf : AuxNs46 f := by
    have := hM.map₂ (fun x y => c⁻¹ * (x - y)) _ _ (by simp) (log_lem_20 hM s) (log_lem_20 hM t)
    simpa only [← e, inv_mul_cancel_left₀ hc.ne'] using this
  have sc : AuxNs46 (c • f) := hM.map₂ (fun x _ => c * x) f f (by simp) sf sf
  have h1 := hM.fld_1035.add _ _ sc (log_lem_20 hM t)
  have e2 : (c • f + fun b : aux_sym_3292 L τ => Real.log (⨆ i, (b.1 (t i) : ℝ))) =
      fun b : aux_sym_3292 L τ => Real.log (⨆ i, (b.1 (s i) : ℝ)) := funext fun b => by simp [e]
  rw [e2, hM.fld_1035.smul _ _ sf] at h1
  unfold aux_decl_389
  rw [h1]
  exact le_add_of_nonneg_left (mul_nonneg hc.le h)

theorem aux_sym_110 {c : ℕ} {ε h u : ℝ} (hε : 0 < ε) (hh : 0 ≤ h) (hu : u ≤ c * (h + 1)) :
    u / ((c * ⌈ε⁻¹⌉₊ : ℕ) + 1) ≤ ε * h + c := by
  have h1 : 1 ≤ ε * ⌈ε⁻¹⌉₊ := by
    simpa [hε.ne'] using mul_le_mul_of_nonneg_left (Nat.le_ceil ε⁻¹) hε.le
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have hk : (0 : ℝ) ≤ ⌈ε⁻¹⌉₊ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  push_cast
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hc hh)
  have h3 := mul_nonneg hε.le hh
  have h4 := mul_nonneg hc (mul_nonneg hc hk)
  nlinarith

end AuxNs3149

open AuxNs3149 in
theorem aux_sym_6893 : auxDef_4231 := by
  intro aux_sym_1012 hP h_step_5812 D aux_sym_1065 A h_step_36575 hA P _ V κ _ a R h_step_49178 aux_sym_2682 thin f ε ⟨I, J, S, T, n, aux_sym_5630, hS, hT, hf⟩ h_step_22221
  have := hS.1.1
  have := hT.1.1
  have hQ : auxDef_8412 V (fun π => I π ⊕ J π) fun π τ => Sum.elim (S π τ) (T π τ) := ⟨hS.1.aux_sym_39 hT.1,
    A.elim (P := Σ π, I π ⊕ J π) (V := fun p => V p.1) (I := fun p => I p.1) (J := fun p => J p.1)
      (f := fun p τ => Sum.elim (S p.1 τ) (T p.1 τ)) (fun p => p.2)
      (fun _ _ ρ h_step_9295 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hS.2 (h_step_9295.aux_decl_341.aux_lem_24839 _))
      (fun _ _ ρ h_step_9295 i => A.pull (ρ := fun p => ⟨(ρ p).1, i p⟩) hT.2 (h_step_9295.aux_decl_341.aux_lem_24839 _))⟩
  obtain ⟨c, aux_sym_6077, hc⟩ := hA P V κ a R h_step_49178 aux_sym_2682 thin _ _ hQ
  obtain ⟨C, aux_sym_2812, hC⟩ := h_step_36575 P I J _ (fun π => c π * ⌈(ε π)⁻¹⌉₊) hS.1 hT.1 (complex_eq_lem_37 D aux_sym_1065 aux_sym_2682 hQ) (aux_sym_6077.mul h_step_22221.aux_sym_145)
  refine ⟨fun π => c π + |C π|, aux_sym_6077.aux_decl_221.aux_lem_30031 aux_sym_2812.aux_lem_90, fun π hε hm σ y hy E _ _ _ X hE => ?_⟩
  have hn : (0 : ℝ) < n π + 1 := by positivity
  have aux_sym_2110 : ∀ {k : Type} [Field k] (x : V π → k) (v v' : AbsoluteValue k ℝ), (n π + 1) * f π ⟨k, x, v⟩ =
      Real.log (⨆ i, v (S π ⟨k, x, v'⟩ i)) - Real.log (⨆ i, v (T π ⟨k, x, v'⟩ i)) := fun x v v' =>
    (hf π _).2.2.trans (congrArg₂ _ (congrArg _ (iSup_congr fun i => congrArg v (aux_lem_150 hS π x _ _ i)))
      (congrArg _ (iSup_congr fun i => congrArg v (aux_lem_150 hT π x _ _ i))))
  let s : I π → aux_sym_7787 := S π ⟨aux_sym_7787, y, .trivial⟩
  let t : J π → aux_sym_7787 := T π ⟨aux_sym_7787, y, .trivial⟩
  have s0 : s ≠ 0 := (hf π ⟨aux_sym_7787, y, .trivial⟩).1
  have t0 : t ≠ 0 := (hf π ⟨aux_sym_7787, y, .trivial⟩).2.1
  have h1 := hC π (by
    rintro L τ hτ s - t - ⟨x, hx, e⟩
    obtain rfl : s = S π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inl i)
    obtain rfl : t = T π ⟨ℂ, x, .trivial⟩ := funext fun i => e (.inr i)
    exact aux_lem_9735 (aux_sym_1012.mean L ℂ τ hτ) _ _ hn _ (fun b => aux_sym_2110 x (aux_sym_7835 b.1) .trivial) (hm L τ hτ x hx))
    σ s s0 t t0 ⟨σ ∘ y, hy, fun i => (RingHomComplexNs2.map hQ π σ y .trivial _ i).symm⟩
  have h0 : 0 ≤ ht (y ∘ a π) := (hP.part.1 _ _ (y ∘ a π) _ fun j => .inr (.inr ⟨j, rfl⟩)).1
  have h2 := aux_sym_110 (u := ht (Sum.elim s t)) hε h0 (hc π σ y .trivial hy).1
  choose y₀ hy₀ using hE
  obtain rfl : y = algebraMap E aux_sym_7787 ∘ y₀ := funext fun v => (hy₀ v).symm
  obtain ⟨fs, aux_sym_4847⟩ := (hP.sum E X _ s fun i => ⟨_, (RingHomComplexNs2.map hS π _ y₀ .trivial _ i).symm⟩).1 s0
  obtain ⟨aux_sym_8806, aux_sym_4369⟩ := (hP.sum E X _ t fun i => ⟨_, (RingHomComplexNs2.map hT π _ y₀ .trivial _ i).symm⟩).1 t0
  obtain ⟨-, add, smul, -⟩ := h_step_5812 E X
  obtain ⟨f1, e1⟩ := smul (fun v => Real.log (⨆ i, v (t i))) (-1) aux_sym_8806
  obtain ⟨f2, e2, -⟩ := add (fun v => Real.log (⨆ i, v (s i))) _ fs f1
  obtain ⟨aux_sym_2616, aux_sym_7858⟩ := smul _ (n π + 1 : ℝ)⁻¹ f2
  have e : (fun v => f π ⟨aux_sym_7787, algebraMap E aux_sym_7787 ∘ y₀, v⟩) = fun v => (n π + 1 : ℝ)⁻¹ *
      (Real.log (⨆ i, v (s i)) + -1 * Real.log (⨆ i, v (t i))) := funext fun v => by
    rw [eq_inv_mul_iff_mul_eq₀ hn.ne', aux_sym_2110 _ v .trivial, neg_one_mul, ← sub_eq_add_neg]
  rw [e]
  refine ⟨aux_sym_2616, ?_⟩
  rw [aux_sym_7858, e2, e1, aux_sym_4847, aux_sym_4369, le_inv_mul_iff₀ hn]
  have hd : (0 : ℝ) ≤ finrank ℚ E := Nat.cast_nonneg _
  generalize ht ((algebraMap E aux_sym_7787 ∘ y₀) ∘ a π) = h at *
  have h3 : aux_decl_136 t - aux_decl_136 s ≤ ε π * h + (c π + |C π|) := by linarith [le_abs_self (C π)]
  have h4 := mul_le_mul_of_nonneg_left h3 hd
  have h5 : 0 ≤ n π * (finrank ℚ E * (ε π * h + (c π + |C π|))) := by positivity
  linarith

end aux_sym_5167.aux_sym_7037
