import Proofs.Matrix.MatrixTraceLinearMapLe4
import Proofs.MvPolynomial.MvpolyMatrixComplex102
import Proofs.Convex.ConvexMvpolyMatrix10

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace aux_sym_4729.AuxNs3530.AuxNs6027
open Matrix aux_sym_6671 aux_sym_6671.AuxStruct54 MvPolynomial aux_sym_4729.K
variable {D : AuxStruct54} {R a b k r r' M M' : ℕ} {F : ℕ → ℕ}

theorem aux_lem_6520 {c : aux_sym_2962.AuxStruct76 D} (h : AuxNs475.aux_sym_2949 D c a) (l : a ≤ b) : AuxNs475.aux_sym_2949 D c b :=
  have l' : (a : ℝ) ≤ b := Nat.cast_le.2 l
  ⟨⟨h.sz.1.trans l', fun i p => (h.sz.2 i p).imp (·.trans l') (·.trans l')⟩, fun y u => ⟨(h.aux_sym_3452 y u).1.trans l', fun v w => (h.aux_sym_3452 y u).2 v
    (Metric.closedBall_subset_closedBall (inv_anti₀ (aux_sym_3388.aux_lt_lem_489 (b := a) (y := y)) (aux_sym_3388.aux_le_lem_5750 l)) w)⟩,
    let ⟨e, Ψ, p, q, s, t, u⟩ := h.mid; ⟨e, Ψ, p, q, s, t, fun i j => (u i j).imp (·.trans l') (·.trans l')⟩⟩
theorem wt {η : aux_sym_3583 D.n ℝ → Fin r → ℂ} (h : aux_sym_2962.AuxStruct50 M k η) : AuxStruct23.aux_sym_7418 D M η k := ⟨h.2.1, fun j f => ⟨h.2.2.2.2 j f, fun ⟨_, p, q⟩ =>
  aux_sym_7188.K.aux_lem_7548 (aux_sym_7188.K.eval_of_mvpoly_complex_lem (wt := 1) (fun o => (mul_one k).symm ▸ h.2.2.1 o) p) q⟩⟩
theorem aux_lem_2764 (D : AuxStruct54) : aux_sym_3340 D D 1 0 := ⟨fun x => by simp, ⟨by ext i j; simp [ad, Matrix.mul_apply],
  le_bot_iff.1 (Submodule.span_le.2 (by
    rintro _ ⟨x, -, y, h, rfl⟩
    rw [(Submodule.mem_bot ℚ).1 ((show D.aux_decl_364 0 ≤ ⊥ from sInf_le ⟨fun x _ z u => by
      rw [(Submodule.mem_bot ℚ).1 u, Matrix.mulVec_zero]; exact zero_mem _, zero_mem _⟩) h), Matrix.mulVec_zero]
    exact zero_mem _))⟩, fun y u => by rwa [aux_sym_4062, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero]⟩
theorem aux_sym_1656 {S : aux_sym_10109} (nm : AuxNs3439 F S) (h : aux_sym_2788 D R) (l : AuxNs34 M R) (l' : AuxNs34 M' R) : aux_sym_7604 (F R) (complexDef_366 D.X ((S.C D).θ M) ((S.C D).θ M')) := by
  have aux_sym_6736 : 1 ≤ R := l.1.trans_le l.2.2
  have d := nm.aux_sym_8744 D D 1 0 M M' R h h l l' (fun i j => by
    rw [Matrix.one_apply]
    split_ifs
    exacts [by simpa using AuxNs924.aux_lem_17504 (K := ℚ) (c := 1) (by simpa using aux_sym_6736) aux_sym_6736, AuxNs924.aux_sym_738 aux_sym_6736]) (fun _ => AuxNs924.aux_sym_738 aux_sym_6736) (aux_lem_2764 D)
  simpa only [aux_sym_4062, Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mulVec, add_zero] using d
theorem complex_eq_lem_132 (B : aux_sym_6058 R) {T : (Fin r → ℂ) × (Fin r' → ℂ) → Prop} (h : aux_sym_7604 a T) (l : a ≤ R) (u : r ≤ R) (u' : r' ≤ R) :
    aux_sym_7604 (A 9 R) (· ∈ {p : Fin (r + r') → ℂ | ∃ x x', T (x, x') ∧ p = Fin.append x x'}) := by
  have : aux_sym_2733 (aux_sym_10768 B) a 0 := ⟨l⟩
  have : aux_sym_2733 (aux_sym_10768 B) r 0 := ⟨u⟩
  have : aux_sym_2733 (aux_sym_10768 B) r' 0 := ⟨u'⟩
  have d := (aux_sym_7622.aux_decl_157 (s := aux_sym_10768 B) h).comp (Fin (r + r') → ℂ) (fun p => (p ∘ Fin.castAdd r', p ∘ Fin.natAdd r)) _
  refine ((d.up (j := 9)).aux_decl_314 fun _ p => ⟨?_, fun t => ⟨_, _, t, Fin.append_castAdd_natAdd.symm⟩⟩).h
  rintro ⟨x, x', t, rfl⟩
  exact (congrArg T (Prod.ext (_root_.funext (Fin.append_left x x')) (_root_.funext (Fin.append_right x x')))).mpr t

theorem aux_lem_15364 (F : ℕ → ℕ) (S : aux_sym_10109) : auxDef_12239 F S := fun zp aux_sym_4070 g nm wr ge aux_sym_3555 nu aux_sym_2765 aux_sym_7980 lo D M R h aux_sym_2908 => by
  obtain ⟨-, c, hB, aux_sym_3824⟩ := ge D R _ h le_rfl
  have aux_sym_2187 : ∀ x, aux_sym_6058 x → AuxNs34 3 x := fun x u => ⟨by decide, dvd_rfl, le_trans (by decide) u⟩
  have aux_sym_1186 := nm.nm D 3 R h (aux_sym_2187 R h.1)
  have aux_sym_9297 := nm.nm D M R h aux_sym_2908
  obtain ⟨k, aux_sym_5336, bs⟩ := aux_sym_1186.bs
  have r1 := J.aux_le_lem_12 g R
  have r2 := J.aux_le_lem_12 g (F R)
  have h1 := aux_sym_3388.aux_lem_30134 h r1
  have B := (aux_sym_3388.aux_lem_30134 h1 r2).1
  obtain ⟨t, Q, -, hQ⟩ := wr D 3 _ h1 (aux_sym_2187 _ h1.1) c.toAuxStruct68 k aux_sym_5336 bs
  have aux_sym_6886 : ∀ J, ∀ x, F (F R) ≤ x → AuxNs30 x (Q J) := fun J x u => ⟨((hQ J).1.totalDegree_le.trans ((AuxNs4961.ad h1.1 (AuxNs4961.aux_sym_255 h1.1 (AuxNs4961.aux_sym_151 aux_sym_5336) (AuxNs4961.ad h1.1
    (AuxNs4961.aux_sym_151 ((aux_sym_9794 c.toAuxStruct68).trans h1.2.1.1)) (AuxNs4961.aux_sym_2745 h1.1 (by decide)))) (AuxNs4961.aux_sym_2745 h1.1 (by decide))).trans (g.le _))).trans u,
    fun m => AuxNs924.aux_sym_8505 ((hQ J).2.1 m) u⟩
  have t1 := aux_sym_4070 D _ c.toAuxStruct68 _ _ k t Q h1.1 r2 (aux_sym_1186.r.trans r2) (aux_sym_5336.trans r2) aux_sym_3824.sz.1 hB aux_sym_1186.sc (aux_sym_7980 D _ _ h1 le_rfl) (lo D _ _ h1 le_rfl)
    fun J => ⟨aux_sym_6886 J _ le_rfl, (hQ J).2.2 _ aux_sym_10665.P.aux_sym_4150⟩
  obtain ⟨ζ, N, z, aux_sym_3759, aux_sym_10678, aux_sym_3395, pt⟩ := zp _ (AuxNs4961.aux_sym_7269 (j := 9) B)
  have pa := pt _ _ (complex_eq_lem_132 B (aux_sym_1656 nm h (aux_sym_2187 R h.1) aux_sym_2908) r2 (aux_sym_1186.r.trans r2) (aux_sym_9297.r.trans r2))
  rw [AuxNs4961.aux_eq_lem_6854] at z aux_sym_10678 aux_sym_3395 pa
  have L : A 12 (F (F R)) ≤ aux_sym_8270 F R := aux_sym_3388.aux_le_lem_3118 g R (i := 2) (k := 99)
  have aux_sym_1252 : F R ≤ A 12 (F (F R)) := AuxNs4961.aux_sym_151 r2
  have aux_sym_6682 := aux_sym_3388.aux_lem_30134 h1 aux_sym_1252
  have n0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 aux_sym_3759.ne'
  refine ⟨c, ζ, AuxNs924.aux_sym_8505 z ((AuxNs4961.aux_le_lem_8047 (by decide)).trans L), _, L, ⟨aux_sym_6682.1, aux_sym_6682.2.1, ⟨aux_sym_2908.1, aux_sym_2908.2.1, aux_sym_2908.2.2.trans (r1.trans aux_sym_1252)⟩, aux_sym_1186.r.trans aux_sym_1252,
    aux_sym_9297.r.trans aux_sym_1252, aux_lem_6520 aux_sym_3824 aux_sym_1252⟩, ⟨k, aux_sym_5336.trans aux_sym_1252, wt bs, t / N, fun J => (N : ℂ) • Q J, t1.trans ?_, fun J =>
      ⟨(homogeneousSubmodule _ ℂ _).smul_mem _ (hQ J).1, aux_lem_11790 (aux_sym_3395 _ _ (aux_sym_6886 J _ (AuxNs4961.aux_sym_151 le_rfl))) (AuxNs4961.aux_le_lem_8047 (by decide)), fun y u => ?_⟩⟩,
    ⟨nu D R _ h aux_sym_1252, aux_sym_2765 D R _ h aux_sym_1252⟩, fun γ u => ?_, pa⟩
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (AuxNs4961.aux_sym_255 B (AuxNs4961.aux_le_lem_8047 (j := 6) (by decide)) aux_sym_10678)) (norm_nonneg _))
    rw [norm_div, Complex.norm_natCast, Nat.cast_mul, mul_assoc, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 aux_sym_3759.ne')]
  · rw [(hQ J).2.2 y u, smul_eval, ← mul_assoc, div_mul_cancel₀ _ n0]
  · obtain ⟨x, p, -, q⟩ := ((aux_sym_3555 D R h).2.2 M aux_sym_2908.1 aux_sym_2908.2.2).2 γ ((show D.aux_sym_5807 3 ≤ D.aux_sym_5807 1 from
      Subgroup.closure_mono fun _ v => And.intro v.1 fun _ _ => one_dvd _) u)
    exact ⟨x, aux_sym_3388.aux_lem_14130 p aux_sym_1252, q⟩

end aux_sym_4729.AuxNs3530.AuxNs6027
