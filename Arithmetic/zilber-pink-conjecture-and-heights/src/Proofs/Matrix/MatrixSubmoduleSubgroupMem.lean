import Proofs.IntermediateField.IntermediateFieldMatrixDetLe9
import Proofs.Matrix.MatrixSubmoduleLinearMap78

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_3000.aux_sym_2152
open Matrix aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64
open AuxNs6498 (aux_sym_360 aux_sym_10430 Eqv aux_sym_10349 aux_sym_3395 aux_decl_38 aux_sym_79 aux_sym_326)
open aux_sym_2902 (aux_lem_1067 aux_sym_6933 aux_lem_4726 aux_lem_30736 aux_sym_6724 aux_sym_9260 auxDef_13783 aux_lem_419)
open aux_sym_4504.K (aux_sym_10111)
variable {D : AuxStruct54} {n M N Q R p j : ℕ} {γ β : aux_sym_5527 D.n} {v : aux_sym_360 p} {V : ValuationSubring ℂ} {U U' : aux_sym_5046 D.n ℤ}
theorem complex_mem_of_sum_lem {b k : ℕ} {z : aux_sym_5046 D.n ℂ} {a : Fin k → ℂ} {Y : Fin k → aux_sym_5046 D.n ℤ} (ha : ∀ i, aux_sym_4729.aux_sym_1701 b (a i))
    (hY : ∀ i x, Y i * ad D.L ℤ x = ad D.L ℤ x * Y i) (he : z = ∑ i, a i • aux_decl_38 (aux_sym_3395 (Y i))) :
    aux_sym_4729.Ab b fun _ V => ∀ N (U : aux_sym_5046 D.n ℤ), aux_sym_3535 N U → ∀ i j, (aux_sym_7115 (aux_sym_2648 U) * z - z * aux_sym_7115 (aux_sym_2648 U) : aux_sym_5046 D.n ℂ) i j ∈ aux_sym_4569 V N := by
  replace he : z = ∑ t, a t • aux_sym_7115 (aux_sym_2648 (Y t)) := he
  refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.of_complex_lem_823 fun t => aux_sym_4729.M.aux_mem_lem_463 (ha t)) fun p V _ _ h N U c i j => ?_
  rw [he, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Matrix.sum_apply]
  refine sum_mem fun t _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
  exact aux_lem_28156 (h t) (aux_lem_8613 (c _ (hY t)) i j)
theorem aux_lem_5564 {ℱ : ℕ → ℕ} (aux_sym_2 : aux_sym_2962.aux_sym_6966) (en : aux_sym_4729.M.aux_sym_6966 ℱ) {R : ℕ} (s₀ : aux_sym_4729.aux_sym_2788 D R) :
    aux_sym_4729.Ab (ℱ R) fun _ V => ∀ N (U : aux_sym_5046 D.n ℤ), aux_sym_3535 N U → aux_sym_1951 V N U := by
  obtain ⟨e, aux_sym_1889, -, -⟩ := aux_sym_2 D
  have ce := (aux_sym_2962.AuxNs4467.aux_sym_119 aux_sym_1889).map Complex.ofRealHom
  obtain ⟨al, k₀, a₀, Y₀, ha₀, h_step_50514, he₀⟩ := en D R e s₀ aux_sym_1889
  replace he₀ : e.map Complex.ofRealHom = ∑ i, a₀ i • aux_decl_38 (aux_sym_3395 (Y₀ i)) := he₀
  refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (complex_mem_of_sum_lem ha₀ h_step_50514 he₀) (aux_sym_4729.M.of_complex_lem_823 fun q : _ × _ => aux_sym_4729.M.aux_mem_lem_463 (c := e.map Complex.ofRealHom q.1 q.2) (al q.1 q.2)))
    fun p V _ _ ⟨a, b⟩ N U c x aux_sym_8863 aux_sym_5653 => ?_
  have z : e.map Complex.ofRealHom *ᵥ x = 0 := L.aux_eq_zero_lem_300 D.mem (by
    rw [ce.ad, ← ce]
    refine Matrix.ext fun i k => congrFun (f := ad D.L ℂ x *ᵥ aux_sym_135 (e.col k)) (g := 0) ?_ i
    rw [L.aux_eq_lem_10312, neg_eq_zero, ← mulVec_single_one]
    have := (aux_sym_1889.2 (Pi.single k 1)).1
    generalize e *ᵥ Pi.single k 1 = t at this
    induction this using Submodule.span_induction with
    | mem y h => exact aux_sym_5653 y h
    | zero => rw [show aux_sym_135 (0 : aux_sym_3583 D.n ℝ) = 0 from funext fun _ => Complex.ofReal_zero, L.aux_eq_zero_lem_1359, zero_mulVec]
    | add s t _ _ h h' => rw [show aux_sym_135 (s + t) = aux_sym_135 s + aux_sym_135 t from funext fun _ => Complex.ofReal_add _ _, L.aux_sym_5935, add_mulVec, h, h', add_zero]
    | smul s t _ h => rw [show aux_sym_135 (s • t) = (s : ℂ) • aux_sym_135 t from funext fun _ => Complex.ofReal_mul _ _, L.aux_sym_8511, smul_mulVec, h, smul_zero])
  have aux_sym_1377 := aux_mem_lem_2276 (aux_mem_lem_1277 U) aux_sym_8863
  refine ⟨aux_sym_7115 (aux_sym_2648 U) *ᵥ x - e.map Complex.ofRealHom *ᵥ aux_sym_7115 (aux_sym_2648 U) *ᵥ x, fun i => sub_mem (aux_sym_1377 i) (aux_mem_lem_2276 (fun i k => b (i, k)) aux_sym_1377 i),
    fun y h => ?_, fun i => ?_⟩
  · rw [mulVec_sub, mulVec_mulVec _ _ (e.map _), AuxStruct54.aux_sym_905, ce, ← ce.ad, show e.map Complex.ofRealHom *ᵥ aux_sym_135 y = aux_sym_135 y from
      (L.eq_of_matrix_lem_759 e y).symm.trans (congrArg aux_sym_135 (aux_sym_1889.1 y h)), sub_self]
  · have := neg_mem (aux_mem_lem_793 (a N U c) aux_sym_8863 i)
    rwa [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, z, mulVec_zero, zero_sub, Pi.neg_apply, neg_neg, ← sub_sub_cancel (aux_sym_7115 (aux_sym_2648 U) *ᵥ x)
      (_ *ᵥ _)] at this
theorem aux_lem_8817 {ℱ : ℕ → ℕ} {S : aux_sym_10109} (aux_sym_10862 : aux_sym_4729.AuxStruct114 ℱ) (aux_sym_2 : aux_sym_2962.aux_sym_6966) (aux_sym_3795 : aux_sym_2902.auxDef_306) (aux_sym_1573 : auxDef_9884) (en : aux_sym_4729.M.aux_sym_6966 ℱ) (aux_sym_6360 : aux_sym_4729.M.coprimeDef_10 ℱ S) : aux_sym_4729.M.coprimeDef_20 (aux_sym_4729.aux_sym_8270 ℱ) S := fun D C M T o m R z₀ => by
  obtain ⟨M0, aux_sym_7414, is, _, _⟩ := z₀.aux_sym_6542
  have := aux_sym_10862.aux_sym_78 z₀.sd.1
  refine aux_sym_4729.M.of_prime_lem_133 (aux_sym_4729.M.aux_lem_9917 (aux_lem_5564 aux_sym_2 en z₀.sd) (aux_sym_6360 D C M T o m R z₀).2.1) fun p V hp _ ⟨cm, aux_sym_6360⟩ lt σ y y' u Ψ N j A k _ a cN l => ?_
  obtain ⟨A', l', aux_sym_966, -⟩ := aux_sym_6360 lt N j cN
  obtain rfl : A = A' := Subgroup.ext fun g => (l g).trans (l' g).symm
  obtain ⟨u', wf, k', -⟩ := (aux_lem_419 D (auxDef_13783 C) σ y y' u k).1
  have aux_sym_3759 := Nat.mul_pos (Nat.pos_of_ne_zero fun z : N = 0 => hp.ne_one (by simpa [z] using cN)) (pow_pos hp.pos j)
  have aux_sym_9284 : 0 < M * N * p ^ j := mul_assoc M N _ ▸ Nat.mul_pos M0 aux_sym_3759
  have aux_sym_7579 := Nat.mul_pos M0 aux_sym_9284
  have aux_sym_1945 : ∀ {σ y y' u} R, C.AuxNs1714 σ y y' u → 0 < R → p ^ j ∣ R → aux_sym_1951 V (p ^ j) (u R) := fun R k r d =>
    cm _ _ fun z c => aux_sym_9260 d (aux_sym_3795 D C _ _ _ _ k z c R r)
  have aux_sym_10871 := fun {γ β g g' f} => aux_sym_110 (γ := γ) (β := β) (g := g) (g' := g') (f := f) aux_sym_1573 is M0 aux_sym_7414 k a aux_sym_9284
    (fun g γ h e => (l g).2 ⟨γ, aux_lem_22754 h, e⟩) aux_sym_966.2.1
  have fx : ∀ f, Ψ f ∈ T.aux_sym_35 A ↔ f ∈ T.aux_sym_35 A := fun f => ⟨fun r g h => ?_, fun r g' h => ?_⟩
  · refine ⟨fx, fun g hg g' hg' h => ?_⟩
    obtain ⟨γ, hγ, e⟩ := (aux_sym_9676 is).1 hg
    obtain ⟨γ', hγ', e'⟩ := (aux_sym_9676 is).1 hg'
    obtain ⟨β, hβ, c⟩ := aux_mem_lem_149 k aux_sym_7579 aux_sym_7414 (Dvd.intro _ rfl) hγ
    obtain ⟨b, aux_sym_8738⟩ := aux_eq_lem_7718 o hβ
    have aux_sym_8675 := mul_mem (inv_mem hg') ((aux_sym_9676 is).2 ⟨β, hβ, aux_sym_8738⟩)
    obtain ⟨s, aux_sym_10768, w⟩ := aux_decl_321 (g := g'⁻¹ * b) aux_sym_966.1 aux_sym_966.2.1 (fun f r => by
      obtain ⟨f, rfl⟩ := Ψ.surjective f
      replace r := (fx f).1 r
      rw [aux_eq_lem_12397, ← aux_sym_10871 hγ hβ e aux_sym_8738 c r fun s a => by
        rw [← aux_eq_lem_12397, show s * g = g * (g⁻¹ * s * g) by group, aux_eq_lem_12397, r (g⁻¹ * s * g) (aux_sym_966.2.2.conj_mem' ⟨s, aux_sym_966.2.1 a⟩ a ⟨g, hg⟩)],
        h f r, ← aux_eq_lem_12397, inv_mul_cancel, map_one]; rfl) (o.sec y)
    obtain rfl := inv_mul_eq_one.1 (m.free _ (mul_mem (inv_mem (aux_sym_966.2.1 aux_sym_10768)) aux_sym_8675) (o.sec y) 1 (by rw [mul_smul, w, inv_smul_smul, one_smul]))
    obtain ⟨t, rfl⟩ : ∃ t, β = γ' * t := ⟨γ'⁻¹ * β, by group⟩
    replace aux_sym_10768 := (aux_sym_5324 (γ := t) l (by rw [map_mul, aux_sym_8738, aux_lem_16098, e', ← aux_lem_16098, ← map_mul, inv_mul_cancel_left])).1 aux_sym_10768
    have d : N * p ^ j ∣ M * (M * N * p ^ j) := ⟨M * M, by ring⟩
    have co := (wf.aux_sym_6375 _ _ aux_sym_7579 d).1
    replace c := aux_lem_30736 (aux_sym_6724 co aux_sym_6933) (aux_lem_30736 (aux_sym_9260 d c) (aux_sym_6724 aux_sym_6933 (aux_lem_4726 co)))
    rw [e, e', show aux_sym_3395 _ * aux_sym_9587 γ = aux_sym_2648 _ from (map_mul aux_sym_2648 _ _).symm, show aux_sym_9587 γ' * aux_sym_3395 _ = aux_sym_2648 _ from (map_mul aux_sym_2648 _ _).symm]
    refine ⟨?_, aux_lem_3537 (aux_sym_1059 (aux_sym_9260 (Dvd.intro_left _ rfl) c)) (aux_lem_18291 (aux_sym_1945 _ k aux_sym_3759 (Dvd.intro_left _ rfl)) γ'.1 aux_sym_10768.2)⟩
    choose Z aux_sym_5944 using aux_lem_30736 (aux_sym_9260 (Dvd.intro _ rfl) c) (aux_sym_6724 (aux_sym_6724 (aux_sym_6933 (A := γ'.1))
      (aux_sym_9260 (Dvd.intro_left _ rfl) (aux_sym_8451 aux_sym_10768.1))) aux_sym_6933)
    exact ⟨0, of Z, Matrix.ext fun s t => by simpa using congrArg (Int.cast : ℤ → ℚ) (aux_sym_5944 s t)⟩
  · obtain ⟨γ, hγ, e⟩ := (l g).1 h
    obtain ⟨A₁, o₁, f₁⟩ := T.aux_sym_10587 f
    obtain ⟨A₂, o₂, f₂⟩ := T.aux_sym_10587 (T.ρ g f)
    obtain ⟨Q, q, hQ⟩ := (o.op _).1 ((T.up _ m.op.1).2.1 _ ((T.up _ o₁).2.1 _ o₂))
    have q' := Nat.mul_pos q aux_sym_9284
    have d : M * N * p ^ j ∣ M * (Q * (M * N * p ^ j)) := ⟨M * Q, by ring⟩
    have hM := aux_sym_10111 (Dvd.intro _ rfl) hγ.1
    obtain ⟨β, hβ, c⟩ := aux_mem_lem_149 k (Nat.mul_pos M0 q') aux_sym_7414 (Dvd.intro _ rfl) hM
    obtain ⟨b, aux_sym_8738⟩ := aux_eq_lem_7718 o hβ
    exact Ψ.injective ((aux_sym_110 aux_sym_1573 is M0 aux_sym_7414 k a q' (fun g γ h => hQ g γ (aux_sym_10111 (Dvd.intro _ rfl) h)) inf_le_left hM hβ e aux_sym_8738 c
      (fun g a => f₁ g a.2.1) fun g a => f₂ g a.2.2).trans (r b ((l b).2 ⟨β, aux_lem_27098 d (wf.inv _ (Nat.mul_pos M0 q')).2 c
        (aux_sym_1945 _ k' (Nat.mul_pos M0 q') ((Dvd.intro_left _ rfl).trans d)) hβ hγ, aux_sym_8738⟩)))
  · obtain ⟨β, hβ, e⟩ := (l g').1 h
    have hM := aux_sym_10111 (Dvd.intro _ rfl) hβ.1
    obtain ⟨γ, hγ, c⟩ := aux_mem_lem_149 k' aux_sym_7579 aux_sym_7414 (Dvd.intro _ rfl) hM
    obtain ⟨g, eg⟩ := aux_eq_lem_7718 o hγ
    have := r g ((l g).2 ⟨γ, aux_lem_27098 (Dvd.intro_left _ rfl) (wf.inv _ aux_sym_7579).1 c (aux_sym_1945 _ k aux_sym_7579 ⟨M * (M * N), by ring⟩) hγ hβ, eg⟩)
    rw [← aux_sym_10871 hγ hM eg e (aux_lem_29421 (wf.inv _ aux_sym_7579).1 (wf.inv _ aux_sym_7579).2 c) r (this.symm ▸ r), this]
end aux_sym_6671.aux_sym_3000.aux_sym_2152
