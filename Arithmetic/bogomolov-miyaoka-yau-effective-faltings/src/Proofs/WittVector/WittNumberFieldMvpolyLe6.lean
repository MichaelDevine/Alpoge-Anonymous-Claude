import Proofs.WittVector.WittNumberFieldMvpoly34
import Proofs.WittVector.WittMvpolyPrime15
import Proofs.WittVector.WittMvpolyPrime17
import Proofs.WittVector.WittMvpolyRingHom14
import Proofs.MvPolynomial.MvpolySubmodulePrimeMem
import Proofs.WittVector.WittMvpolySubmodule52
import Proofs.WittVector.WittMvpolyMatrixEq2

noncomputable section
namespace aux_sym_5167.Flat.One
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058
open aux_sym_5167.AuxNs477
open aux_sym_5167.AuxNs477.aux_sym_9507 (primeSumDef_3 aux_sym_8158)
open aux_sym_4249.aux_sym_1256 (aux_sym_7932)

namespace AuxNs1535

section AuxNs4519

theorem aux_sym_2026 {r : ℕ} (f : aux_sym_371 r) (s l m : ℕ) (hg : 0 < f.aux_sym_5421 s l m) :
    (f.aux_sym_5421 s l m : ℝ) ≤ (aux_sym_4230 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e) - (f.e + m + 1) := by
  unfold aux_sym_371.aux_sym_5421 at hg ⊢
  have h1 : f.e + m + 1 ≤ aux_sym_4230 m * ((f.e - 1) * l - s * f.e) := by omega
  have h2 : s * f.e ≤ (f.e - 1) * l := by
    by_contra h
    rw [Nat.sub_eq_zero_of_le (by omega), mul_zero] at h1
    omega
  have he : 1 ≤ f.e := by
    by_contra h
    rw [show f.e = 0 by omega] at h2 h1
    simp at h1
  rw [Nat.cast_sub h1, Nat.cast_mul, Nat.cast_sub h2, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub he]
  push_cast
  linarith

theorem aux_le_lem_8906 {r : ℕ} (hr : 1 ≤ r) (f : aux_sym_371 r) : 1 ≤ f.e ∧ f.e ≤ r ^ 2 := by
  rcases f with ⟨j, _ | i⟩
  · simp only [aux_sym_371.e, Option.elim]
    exact ⟨hr, by nlinarith⟩
  · simp only [aux_sym_371.e, Option.elim]
    exact ⟨by omega, i.2⟩

end AuxNs4519

section Ring
variable {p : ℕ} [Fact p.Prime] {ι : Type} {m : ℕ}

theorem mem_of_submodule_lem_61 {I : Submodule (aux_sym_7932 p) (AuxStruct4 (aux_sym_7932 p) (auxDef_9428 ι m))} {a b : ℝ} {x H : AuxStruct4 (aux_sym_7932 p) (auxDef_9428 ι m)}
    (hx : x ∈ I * submoduleDef_45 p (auxDef_9428 ι m) (aux_sym_7932 p) 1 a) (hH : H ∈ submoduleDef_45 p (auxDef_9428 ι m) (aux_sym_7932 p) 1 b) :
    H * x ∈ I * submoduleDef_45 p (auxDef_9428 ι m) (aux_sym_7932 p) 1 (a + b) := by
  refine Submodule.mul_induction_on hx (fun i hi n hn => ?_) (fun x y hx hy => ?_)
  · rw [mul_left_comm]
    exact Submodule.mul_mem_mul hi (by rw [add_comm]; exact aux_sym_3570 hH hn)
  · rw [mul_add]
    exact add_mem hx hy

theorem mvpoly_eq_lem_57 (y : ι) (C : ℕ) :
    aux_sym_9980 p (m + 1) (X y ^ C : MvPolynomial ι ℤ) = aux_sym_2528 p (auxDef_9428 ι m) (aux_sym_7932 p) (X y) ^ C := by
  simp [aux_sym_9980, map_pow]

theorem aux_lem_25201 (y : ι) :
    aux_sym_2528 p (auxDef_9428 ι m) (aux_sym_7932 p) (X y) = (aux_sym_3790 p (auxDef_9428 ι m) (aux_sym_7932 p) y).coeff 0 ^ p ^ m := by
  simp [aux_sym_2528, auxDef_9428]

end Ring

section Part
variable {p : ℕ} [Fact p.Prime] {r s l m k : ℕ}

theorem aux_lem_1285 {N₀ D : ℕ} (hN : N₀ ≤ p ^ m * D) :
    ((p ^ m * D - N₀ : ℕ) : ℝ) / p ^ m + (N₀ : ℝ) / p ^ m = D := by
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  rw [Nat.cast_sub hN, ← add_div]
  push_cast
  field_simp
  ring

theorem finset_lem_15 (hr : 1 ≤ r) (f : aux_sym_371 r) (hk : 4 * (r ^ 2 + 2) * auxDef_12073 s l m + 1 ≤ k)
    (P : AuxStruct4 (aux_sym_7932 p) (auxDef_2553 2 (m + 1))) (N₀ : ℕ)
    (hP : P ∈ wittSubmoduleIInfDef p (aux_sym_7932 p) m (fun j => (aux_sym_196 j : AuxNs265 p)) (r ^ 2) l (aux_sym_4230 m) s)
    (hhom : P.IsWeightedHomogeneous (aux_sym_8158 p (auxDef_2553 2 (m + 1))) N₀) :
    AuxNs562 p (m + 1) k aux_sym_371.aux_sym_282 (aux_sym_257 r) (X (.inr (f, 2)) ^ auxDef_12073 s l m)
      (fun _ : Unit => X (.inr (f, 0)) ^ f.aux_sym_5421 s l m) (fun _ => f.aux_sym_5421 s l m * f.aux_sym_257 0) Finset.univ
      (auxDef_79 s l m + auxDef_12073 s l m * f.aux_sym_257 2)
      (ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (fun i => aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_7932 p) (.inl i)) P) := by
  classical
  haveI : CharP (aux_sym_7932 p) p := charP_of_injective_algebraMap (algebraMap (ZMod p) _).injective p
  have hp0 : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) m
  obtain ⟨he1, aux_sym_3326⟩ := aux_le_lem_8906 hr f
  by_cases hP0 : P = 0
  · subst hP0
    rw [AuxNs562, map_zero, mul_zero]
    exact zero_mem _
  have hPdeg : P ∈ submoduleDef_45 p _ (aux_sym_7932 p) 1 (auxDef_79 s l m : ℝ) := by
    have h := (Submodule.mem_inf.1 hP).1
    have he : (2 * ((aux_sym_4230 m : ℝ) * ((l : ℝ) + s))) = (auxDef_79 s l m : ℝ) := by
      unfold auxDef_79
      push_cast
      ring
    rwa [he] at h
  have hframe : P ∈ wittSubmoduleComapDef p (aux_sym_7932 p) m (aux_sym_196 f.1 : AuxNs265 p) f.e
      ((aux_sym_4230 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) := by
    have h := (Submodule.mem_inf.1 hP).2
    simp only [Submodule.mem_iInf] at h
    exact h f.1 f.e he1 aux_sym_3326
  obtain ⟨h_step_5868, h_step_49761⟩ := aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_9507.AuxNs1224.aux_ne_zero_lem_600 hhom
  have hN : N₀ ≤ p ^ m * auxDef_79 s l m := h_step_49761 _ hP0 hPdeg
  have hW := aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_12556
  obtain ⟨w, hw1, aux_sym_5848⟩ := aux_lem_713 (K := aux_sym_7932 p) (ι := AuxNs4792 r) (m := m) aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_674
    (aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2)))
  set c := (aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 2))).coeff 0 ^ (m + 1) with h_step_47321
  set θ : WittVector p (aux_sym_7932 p) := (aux_sym_196 f.1 : AuxNs265 p) with hθ
  set L := WittVector.teichmuller p c * aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inl 0) with h_step_47527
  set U := aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 1)) * w with h_step_6651
  set x : aux_sym_3628 p (Fin 2) (AuxNs1114 p (m + 1) (AuxNs4792 r)) :=
    ![L, WittVector.map C θ * L + aux_sym_3790 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (.inr (f, 0)) ^ f.e * U] with h_step_5469
  set e : aux_sym_3628 p (Fin 2) (AuxNs1114 p (m + 1) (AuxNs4792 r)) := ![0, Flat.symbol p (m + 1) f.aux_sym_282 * w] with h_step_43349
  have aux_sym_3318 : c ^ N₀ * ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (fun i => aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_7932 p) (.inl i)) P =
      ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (x + e) P := by
    rw [← aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_1860 p (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) _
      (fun i => aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_7932 p) (.inl i)) c N₀ P hhom]
    refine congrArg (fun g => g P) (aux_eq_lem_8218 (K := aux_sym_7932 p) (dep := auxDef_2553 2 (m + 1))
      (z := fun i => WittVector.teichmuller p c * aux_sym_3790 p (fun _ : AuxNs4792 r => m + 1) (aux_sym_7932 p) (.inl i))
      (z' := x + e) ?_)
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · simp only [x, e, L, Pi.add_apply, Matrix.cons_val_zero, add_zero]
    · have hs := witt_coeff_lem_10 (p := p) (m := m) f w hw1
      simp only [x, e, Pi.add_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [show auxDef_2553 2 (m + 1) 1 = m + 1 from rfl]
      refine hs.trans (congrArg (WittVector.truncate (m + 1)) ?_)
      simp only [L, U, θ]
      ring
  have aux_sym_5406 : aux_sym_9980 p (m + 1) (X (.inr (f, 2)) ^ auxDef_12073 s l m : MvPolynomial (AuxNs4792 r) ℤ) =
      c ^ (p ^ m * auxDef_79 s l m - N₀) * c ^ N₀ := by
    rw [mvpoly_eq_lem_57, aux_lem_25201, ← pow_add, Nat.sub_add_cancel hN, h_step_47321, ← pow_mul, ← pow_mul]
    congr 1
    unfold auxDef_12073
    ring
  have aux_sym_2202 : ∀ (ω : AuxNs4792 r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ,
      (m + 1) * ω (.inr (f, 2)) + ω (.inl 0) ≤ Λ →
      f.e * ω (.inr (f, 0)) + ω (.inr (f, 1)) + m * ω (.inr (f, 2)) ≤ Λ →
      ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)) + m * ω (.inr (f, 2)) ≤ Λ →
      c ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) ∧
      AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ L ∧ AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ (x 1) ∧
      AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ (e 1) := by
    intro ω hω Λ hL hY aux_sym_5944
    have hn := AuxNs2886.aux_sym_3790 (p := p) (K := aux_sym_7932 p) (m := m) hW hω (.inr (f, 2))
    have h_step_16876 := aux_sym_5848 ω _ (hω _) hω hn
    have hc : c ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) := by
      have := aux_mem_lem_1507 hn.aux_lem_572 (m + 1)
      rw [mul_div_assoc]
      push_cast at this
      exact this
    have h0 := hω (.inr (f, 2))
    have hm0 : 0 ≤ (m : ℝ) * ω (.inr (f, 2)) := mul_nonneg (Nat.cast_nonneg _) h0
    have hc1 : 0 ≤ ((m : ℝ) + 1) * ω (.inr (f, 2)) := by positivity
    have hLc := (AuxNs2886.aux_sym_8355 hW hω hc1 hc).mul hW hω hc1 (hω _) (AuxNs2886.aux_sym_3790 hW hω (.inl 0))
    have aux_sym_4677 := (AuxNs2886.aux_sym_3790 (p := p) (K := aux_sym_7932 p) (m := m) hW hω (.inr (f, 0))).pow hW hω (hω _) f.e
    have hUc := (AuxNs2886.aux_sym_3790 (p := p) (K := aux_sym_7932 p) (m := m) hW hω (.inr (f, 1))).mul hW hω (hω _) hm0 h_step_16876
    have h_step_52113 : 0 ≤ (f.e : ℝ) * ω (.inr (f, 0)) := mul_nonneg (Nat.cast_nonneg _) (hω _)
    have hY' := aux_sym_4677.mul hW hω h_step_52113 (add_nonneg (hω _) hm0) hUc
    have h_step_14401 := (AuxNs2886.const (ι := AuxNs4792 r) (m := m) hW hω θ).mul hW hω le_rfl (add_nonneg hc1 (hω _)) hLc
    have hx1 := h_step_14401.add hW hω (add_nonneg le_rfl (add_nonneg hc1 (hω _))) (add_nonneg h_step_52113 (add_nonneg (hω _) hm0)) hY'
    have h_step_2607 := (AuxNs2886.const (ι := AuxNs4792 r) (m := m) hW hω θ).mul hW hω le_rfl (hω _)
      (AuxNs2886.aux_sym_3790 hW hω (.inl 0))
    have aux_sym_8385 := (AuxNs2886.aux_sym_3790 (p := p) (K := aux_sym_7932 p) (m := m) hW hω (.inl 1)).aux_sym_60 hW hω (hω _) (add_nonneg le_rfl (hω _)) h_step_2607
    have hnl := hn.mul hW hω (hω _) (le_max_of_le_left (hω _)) aux_sym_8385
    have hYE := aux_sym_4677.mul hW hω h_step_52113 (hω _) (AuxNs2886.aux_sym_3790 hW hω (.inr (f, 1)))
    have hZ' := (hnl.aux_sym_60 hW hω (add_nonneg (hω _) (le_max_of_le_left (hω _))) (add_nonneg h_step_52113 (hω _)) hYE).mul hW hω
      (le_max_of_le_right (add_nonneg h_step_52113 (hω _))) hm0 h_step_16876
    simp only [zero_add] at hx1 hZ'
    refine ⟨hc, hLc.mono (by linarith), hx1.mono (max_le (by linarith) (by linarith)), ?_⟩
    have h_step_32611 : AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ (Flat.symbol p (m + 1) f.aux_sym_282 * w) := by
      rw [witt_lem_25, ← map_intCast (WittVector.map (p := p) (C : aux_sym_7932 p →+* AuxNs1114 p (m + 1) (AuxNs4792 r))) (aux_sym_196 f.1)]
      refine hZ'.mono ?_
      have h1 : max (ω (.inr (f, 2)) + max (ω (.inl 1)) (ω (.inl 0)))
          ((f.e : ℝ) * ω (.inr (f, 0)) + ω (.inr (f, 1))) ≤ Λ - m * ω (.inr (f, 2)) :=
        max_le (by linarith) (by linarith)
      linarith
    exact h_step_32611
  have hX := aux_lem_1285 (p := p) (m := m) hN
  have h_step_54353 : 0 ≤ ((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m := by positivity
  have h_step_33655 : 0 ≤ (N₀ : ℝ) / p ^ m := by positivity
  have hA1 : f.e + 2 * m + 2 ≤ 4 * (r ^ 2 + 2) * (m + 1) := by nlinarith [aux_sym_3326]
  have aux_sym_6640 : ((f.e + 2 * m + 2 : ℕ) : ℝ) * auxDef_79 s l m ≤ k := by
    have h := Nat.mul_le_mul_right (auxDef_79 s l m) hA1
    have h' : 4 * (r ^ 2 + 2) * (m + 1) * auxDef_79 s l m = 4 * (r ^ 2 + 2) * auxDef_12073 s l m := by
      unfold auxDef_12073
      ring
    exact_mod_cast (show (f.e + 2 * m + 2) * auxDef_79 s l m ≤ k by omega)
  push_cast at aux_sym_6640
  have hD0 : (0 : ℝ) ≤ auxDef_79 s l m := Nat.cast_nonneg _
  have aux_sym_3753 : ∀ l : AuxNs4792 r, (0 : ℝ) ≤ (1 : AuxNs4792 r → ℝ) l := fun _ => zero_le_one
  obtain ⟨hc1, aux_sym_9303, h_step_23697, aux_sym_1266⟩ := aux_sym_2202 1 aux_sym_3753 (f.e + m + 2)
    (by simp only [Pi.one_apply, mul_one]; linarith) (by simp only [Pi.one_apply, mul_one]; linarith)
    (by simp only [Pi.one_apply, mul_one, max_self]; linarith)
  have hrel : (f.e : ℝ) * f.aux_sym_257 0 + f.aux_sym_257 1 = f.aux_sym_257 2 + 1 := by exact_mod_cast aux_eq_lem_14698 f
  have hwt : ∀ l : AuxNs4792 r, (0 : ℝ) ≤ (aux_sym_257 r l : ℝ) := fun _ => Nat.cast_nonneg _
  obtain ⟨h_step_19795, h_step_35783, h_step_45293, h_step_10824⟩ := aux_sym_2202 (fun l => (aux_sym_257 r l : ℝ)) hwt ((m + 1) * f.aux_sym_257 2 + 1)
    (by simp only [aux_sym_257, Sum.elim_inl, Sum.elim_inr]; push_cast; linarith)
    (by simp only [aux_sym_257, Sum.elim_inl, Sum.elim_inr]; linarith)
    (by simp only [aux_sym_257, Sum.elim_inl, Sum.elim_inr, max_self]; push_cast; linarith)
  have h_step_21559 : ∀ (ω : AuxNs4792 r → ℝ), (∀ l, 0 ≤ ω l) → ∀ Λ : ℝ, 0 ≤ Λ →
      c ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) ω ((m + 1) * ω (.inr (f, 2)) / p ^ m) →
      AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ L → AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ (x 1) →
      AuxNs2886 p (aux_sym_7932 p) (AuxNs4792 r) m ω Λ (e 1) →
      c ^ (p ^ m * auxDef_79 s l m - N₀) * primeSumDef_3 p (aux_sym_7932 p) m P x e ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) ω
        ((p ^ m * auxDef_79 s l m - N₀ : ℕ) * ((m + 1) * ω (.inr (f, 2)) / p ^ m) + Λ * ((N₀ : ℝ) / p ^ m)) := by
    intro ω hω Λ hΛ hc hL hx1 he1
    have aux_sym_8976 := aux_sym_5167.AuxNs477.aux_sym_9507.aux_lem_22027 p (aux_sym_7932 p) (auxDef_9428 (AuxNs4792 r) m) m ω P x e Λ _ hΛ hω ?_ h_step_5868
    · exact aux_sym_3570 (aux_mem_lem_1507 hc _) aux_sym_8976
    · intro i j hj
      fin_cases i
      · refine ⟨hL j hj, ?_⟩
        show (e 0).coeff j ∈ _
        rw [show e 0 = 0 from rfl, WittVector.zero_coeff]
        exact zero_mem _
      · exact ⟨hx1 j hj, he1 j hj⟩
  obtain ⟨R, hR⟩ : ∃ R, primeSumDef_3 p (aux_sym_7932 p) m P x e =
      aux_sym_2528 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (X (.inr (f, 0))) ^ f.aux_sym_5421 s l m * R := by
    by_cases hg : 0 < f.aux_sym_5421 s l m
    · have h := witt_exists_lem (K := aux_sym_7932 p) (ι := AuxNs4792 r) (m := m) θ f.e
        ((aux_sym_4230 m : ℝ) * (((f.e : ℝ) - 1) * l - s * f.e)) P (.inr (f, 0)) L U e (f.aux_sym_5421 s l m) hframe
        (aux_sym_2026 f s l m hg)
      rw [h_step_5469]
      exact h
    · exact ⟨primeSumDef_3 p (aux_sym_7932 p) m P x e, by rw [show f.aux_sym_5421 s l m = 0 by omega, pow_zero, one_mul]⟩
  have h_step_52439 : c ^ (p ^ m * auxDef_79 s l m - N₀) * primeSumDef_3 p (aux_sym_7932 p) m P x e =
      aux_sym_2528 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (X (.inr (f, 0))) ^ f.aux_sym_5421 s l m *
        (c ^ (p ^ m * auxDef_79 s l m - N₀) * R) := by
    rw [hR]
    ring
  have hR1 : c ^ (p ^ m * auxDef_79 s l m - N₀) * R ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) 1 (k : ℝ) := by
    have aux_sym_2439 := h_step_21559 1 aux_sym_3753 ((f.e : ℝ) + m + 2) (by positivity) hc1
    have aux_sym_1386 := aux_sym_2439 aux_sym_9303
    have aux_sym_5010 := aux_sym_1386 h_step_23697
    have hq3 := aux_sym_5010 aux_sym_1266
    have h := aux_mem_lem_1736 (K := aux_sym_7932 p) (ι := AuxNs4792 r) (m := m) (.inr (f, 0)) (f.aux_sym_5421 s l m) 1 _ h_step_52439 hq3
    refine aux_sym_6652 h ?_
    simp only [Pi.one_apply, mul_one]
    have hg0 : (0 : ℝ) ≤ f.aux_sym_5421 s l m := Nat.cast_nonneg _
    have hsplit : ((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have key : ((m : ℝ) + 1) * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ k := by
      have h1 : ((m : ℝ) + 1) * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          ((f.e : ℝ) + m + 2) * ((N₀ : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
            ((((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
        nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_step_54353,
          mul_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) h_step_33655]
      rw [hX] at h1
      linarith
    linarith
  have h_step_38055 : c ^ (p ^ m * auxDef_79 s l m - N₀) * R ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p)
      (fun l => (aux_sym_257 r l : ℝ)) (((auxDef_79 s l m + auxDef_12073 s l m * f.aux_sym_257 2 : ℕ) : ℝ) -
        ((f.aux_sym_5421 s l m * f.aux_sym_257 0 : ℕ) : ℝ)) := by
    have h := aux_mem_lem_1736 (K := aux_sym_7932 p) (ι := AuxNs4792 r) (m := m) (.inr (f, 0)) (f.aux_sym_5421 s l m) (fun l => (aux_sym_257 r l : ℝ)) _ h_step_52439
      (h_step_21559 _ hwt (((m : ℝ) + 1) * f.aux_sym_257 2 + 1) (by positivity) h_step_19795 h_step_35783 h_step_45293 h_step_10824)
    refine aux_sym_6652 h ?_
    simp only [aux_sym_257, Sum.elim_inr]
    have hsplit : ((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) * ((m + 1) * (f.aux_sym_257 2 : ℝ) / p ^ m) =
        (m + 1) * f.aux_sym_257 2 * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    unfold auxDef_12073
    push_cast
    have h_step_13367 : (0 : ℝ) ≤ f.aux_sym_257 2 := Nat.cast_nonneg _
    have key : ((m : ℝ) + 1) * f.aux_sym_257 2 * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
        (((m : ℝ) + 1) * f.aux_sym_257 2 + 1) * ((N₀ : ℝ) / p ^ m) ≤
          auxDef_79 s l m + (m + 1) * auxDef_79 s l m * f.aux_sym_257 2 := by
      have h1 : ((m : ℝ) + 1) * f.aux_sym_257 2 * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
          (((m : ℝ) + 1) * f.aux_sym_257 2 + 1) * ((N₀ : ℝ) / p ^ m) =
            ((m : ℝ) + 1) * f.aux_sym_257 2 * ((((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) +
              (N₀ : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m := by ring
      rw [h1, hX]
      nlinarith
    linarith
  have h_step_41247 : ((N₀ : ℝ) / p ^ m) ≤ k := by
    have h1 : (auxDef_79 s l m : ℝ) ≤ ((f.e : ℝ) + 2 * m + 2) * auxDef_79 s l m := by nlinarith
    linarith
  have h_step_6783 : ∀ j ≤ m, w.coeff j ∈ submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) 1 ((m : ℝ) * p ^ j / p ^ m) := by
    have h := aux_sym_5848 1 1 zero_le_one aux_sym_3753
      (by simpa using AuxNs2886.aux_sym_3790 (p := p) (K := aux_sym_7932 p) (m := m) hW aux_sym_3753 (.inr (f, 2)))
    intro j hj
    simpa using h j hj
  have h_step_40016 : ∀ i, ∀ j ≤ m, (x i).coeff j ∈
      submoduleDef_45 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) 1 (((f.e : ℝ) + m + 2) * p ^ j / p ^ m) := by
    intro i
    fin_cases i
    · exact aux_sym_9303
    · exact h_step_23697
  have hH := mem_of_witt_mvpoly_lem_4 (p := p) (ι := AuxNs4792 r) (κ := aux_sym_371 r) (m := m) (k := k) aux_sym_371.aux_sym_282 f P x w
    ((N₀ : ℝ) / p ^ m) ((f.e : ℝ) + m + 2) (m : ℝ) h_step_5868 h_step_41247 (by positivity) (by positivity) h_step_40016 h_step_6783
  have h_step_8916 : c ^ (p ^ m * auxDef_79 s l m - N₀) *
      (ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (x + e) P - primeSumDef_3 p (aux_sym_7932 p) m P x e) ∈
        submoduleDef_112 p (m + 1) k aux_sym_371.aux_sym_282 := by
    have h := mem_of_submodule_lem_61 hH (aux_mem_lem_1507 hc1 (p ^ m * auxDef_79 s l m - N₀))
    refine SetLike.le_def.1 (mul_le_mul' le_rfl fun z hz => aux_sym_6652 hz ?_) h
    simp only [Pi.one_apply, mul_one]
    have hsplit : ((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) * ((m + 1) / p ^ m) =
        (m + 1) * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) := by ring
    rw [hsplit]
    have h1 : (((f.e : ℝ) + m + 2) + m) * ((N₀ : ℝ) / p ^ m) +
        ((m : ℝ) + 1) * (((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) ≤ ((f.e : ℝ) + 2 * m + 2) *
          ((((p ^ m * auxDef_79 s l m - N₀ : ℕ) : ℝ) / p ^ m) + (N₀ : ℝ) / p ^ m) := by
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (f.e : ℝ) + m + 1) h_step_54353]
    rw [hX] at h1
    linarith
  unfold AuxNs562
  rw [aux_sym_5406, mul_assoc, aux_sym_3318]
  have h_step_3339 : c ^ (p ^ m * auxDef_79 s l m - N₀) * ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (x + e) P =
      c ^ (p ^ m * auxDef_79 s l m - N₀) * (ev (aux_sym_7932 p) (auxDef_2553 2 (m + 1)) (x + e) P - primeSumDef_3 p (aux_sym_7932 p) m P x e) +
        aux_sym_2528 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (X (.inr (f, 0))) ^ f.aux_sym_5421 s l m *
          (c ^ (p ^ m * auxDef_79 s l m - N₀) * R) := by
    rw [← h_step_52439]
    ring
  rw [h_step_3339]
  refine add_mem ?_ ?_
  · exact Submodule.mem_sup_right h_step_8916
  · refine Submodule.mem_sup_left ?_
    have h_step_26873 : aux_sym_2528 p (auxDef_9428 (AuxNs4792 r) m) (aux_sym_7932 p) (X (.inr (f, 0))) ^ f.aux_sym_5421 s l m ∈
        Submodule.span (aux_sym_7932 p) {aux_sym_9980 p (m + 1) (X (.inr (f, 0)) ^ f.aux_sym_5421 s l m : MvPolynomial (AuxNs4792 r) ℤ)} := by
      rw [mvpoly_eq_lem_57]
      exact Submodule.mem_span_singleton_self _
    have hmem := Submodule.mul_mem_mul h_step_26873 (Submodule.mem_inf.2 ⟨hR1, h_step_38055⟩)
    exact Submodule.mem_iSup_of_mem () (Submodule.mem_iSup_of_mem (Finset.mem_univ ()) hmem)

end Part

end AuxNs1535

end aux_sym_5167.Flat.One
