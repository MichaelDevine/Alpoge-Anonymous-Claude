import Proofs.Finset.FinsetListOption

noncomputable section
namespace aux_sym_5167.E.AuxNs3967
open aux_sym_4249
open aux_sym_4249.AuxNs4096 (aux_sym_7815 AuxStruct286)
open aux_sym_4249.AuxNs4096.AuxNs5507 (aux_decl_877)

private theorem sum_le_of_list_lem_3 {α : Type} (l : List α) (X Y : α → ℝ) (c : ℝ)
    (h : ∀ f ∈ l, X f ≤ Y f + c) : (l.map X).sum ≤ (l.map Y).sum + l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have h1 := h a (by simp)
    have h2 := ih fun f hf => h f (by simp [hf])
    linarith

private theorem sum_eq_of_list_lem_7 {α : Type} (l : List α) (u : α → ℝ) (N : ℝ) :
    (l.map fun f => u f * N).sum = (l.map u).sum * N := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, ih, add_mul]

theorem aux_lem_11094 : auxDef_12724 := by
  intro hPl h_step_33947 h_step_50624 h_step_54861 hWs hUp hML h_step_10674 aux_sym_6200 h_step_50846
  intro T s m dp w ε L hH hε hw r hr
  obtain ⟨-, -, h_step_15953, -, -, hlen, -⟩ := aux_sym_6200 T hH.wf T.k le_rfl r hr
  have hN := s.aux_sym_2120
  have hm1 : (1 : ℝ) ≤ m := by
    have h1 := hH.aux_sym_1412
    have h2 := hH.N
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have h_step_16459 : 1 ≤ m := by exact_mod_cast hm1
  have aux_sym_9143 := hH.k
  have h_step_22746 : (up T s true r.S).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T (some r.z) a) :=
    h_step_54861 T s m hH r.z r.T r.θ (hH.wf.rule r hr).1
  have h_step_42528 : (up T s false (r.K T.o)).AuxNs366 (fun a => aux_sym_6738.AuxNs149 T m a ∧ aux_sym_6738.optionDef_3 T none a) :=
    h_step_50624 T s m hH (r.K T.o) (hH.wf.rule r hr).2.1
  have h_step_41470 : aux_decl_877 (up T s true r.S) ≤ 7 * m ^ 2 := by
    simpa [aux_sym_5167.AuxNs441.S, aux_decl_877] using hWs T s m hH true r.S
  have h_step_13535 : aux_decl_877 (up T s false (r.K T.o)) ≤ 7 * m ^ 3 := by
    have h1 := hWs T s m hH false (r.K T.o)
    have h2 : aux_decl_877 (r.K T.o) ≤ m := h_step_15953.trans aux_sym_9143
    calc aux_decl_877 (up T s false (r.K T.o)) ≤ 7 * m ^ 2 * aux_decl_877 (r.K T.o) := h1
      _ ≤ 7 * m ^ 2 * m := Nat.mul_le_mul_left _ h2
      _ = 7 * m ^ 3 := by ring
  have h_step_38127 : m ^ 2 ≤ m ^ 3 := Nat.pow_le_pow_right h_step_16459 (by norm_num)
  have aux_sym_2965 : aux_decl_877 (up T s true r.S) + aux_decl_877 (up T s false (r.K T.o)) ≤ w := by omega
  have h_step_26491 : ((up T s true r.S).eval L.val ⊔ (up T s false (r.K T.o)).eval L.val) ⊓
      L.val (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ) ≤ (up T s false (r.K T.o)).eval L.val := by
    have hc : ((G.AuxStruct286.M T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval L.val ⊓ L.val (G.AuxStruct286.aux_sym_23 T.dep s r.ω r.γ)) ⊔
        (G.AuxStruct286.AuxStruct4 T.dep s : aux_sym_7815 (aux_sym_6738 T)).eval L.val ≤ (up T s false (r.K T.o)).eval L.val :=
      (h_step_50846 T s L.val r).1
    exact (inf_le_inf_right _ (sup_le (hUp T s L.val true r.S) (hUp T s L.val false (r.K T.o)))).trans
      (le_sup_left.trans hc)
  have hl : ((r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum - r.γ * s.N) *
      AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) ≤
      (r.pl.map fun f => L.aux_sym_9982 r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum -
        L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε :=
    L.aux_sym_1049 r hr _ _ (h_step_22746.mono fun _ h => h.1) (h_step_42528.mono fun _ h => h.1) (h_step_22746.mono fun _ h => h.2)
      (h_step_42528.mono fun _ h => h.2) aux_sym_2965
      (fun β => (hUp T s L.val true r.S).trans (hML T s L.val β)) h_step_26491
  have hTS : -((3 * (aux_decl_877 (up T s true r.S) : ℝ) - 2) * ε) ≤ L.Ψ (some r.z) (L.ev T true r.S) :=
    h_step_33947 T s m dp w ε L (some r.z) _ h_step_22746 (by omega)
  have hTK : -((3 * (aux_decl_877 (up T s false (r.K T.o)) : ℝ) - 2) * ε) ≤ L.Ψ none (L.ev T false (r.K T.o)) :=
    h_step_33947 T s m dp w ε L none _ h_step_42528 (by omega)
  have h_step_12256 : (aux_decl_877 (up T s true r.S) : ℝ) + aux_decl_877 (up T s false (r.K T.o)) ≤ w := by exact_mod_cast aux_sym_2965
  have h_step_44231 : -L.Ψ (some r.z) (L.ev T true r.S) - L.Ψ none (L.ev T false (r.K T.o)) + ε ≤ 3 * w * ε := by
    have := mul_le_mul_of_nonneg_right h_step_12256 hε
    nlinarith
  have h_step_17281 : (r.pl.map fun f => L.aux_sym_9982 r f (L.ev T true r.S) (L.ev T false (r.K T.o))).sum ≤
      (r.pl.map fun f => dp r.z f.ϖ * f.g * (AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P) +
        AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ))))).sum * s.N +
      r.pl.length * (10 * w * ε) := by
    have h := sum_le_of_list_lem_3 r.pl (fun f => L.aux_sym_9982 r f (L.ev T true r.S) (L.ev T false (r.K T.o)))
      (fun f => dp r.z f.ϖ * f.g * (AuxStruct315.rel (L.ev T true r.S) (L.ev T false f.P) +
        AuxStruct315.rel (L.ev T true r.S) (L.ev T true (.atom (.t r.z {f.ϖ} r.θ)))) * s.N) (10 * w * ε) fun f hf => by
        have := hPl T s m dp w ε L hH hε hw r hr f hf
        linarith
    rwa [sum_eq_of_list_lem_7] at h
  have hC : (r.pl.map fun f => dp r.z f.ϖ * (f.g * s.N)).sum = (r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N := by
    simp only [← mul_assoc]
    exact sum_eq_of_list_lem_7 _ _ _
  rw [hC] at hl
  have h_step_36817 : (r.pl.length : ℝ) ≤ m := by exact_mod_cast hlen.trans aux_sym_9143
  have hwe : 0 ≤ (w : ℝ) * ε := mul_nonneg (Nat.cast_nonneg _) hε
  have h_step_3376 : (r.pl.length : ℝ) * (10 * w * ε) ≤ 10 * m * w * ε := by
    have := mul_le_mul_of_nonneg_right h_step_36817 hwe
    nlinarith
  have h3 : 3 * (w : ℝ) * ε ≤ 4 * m * w * ε := by nlinarith [mul_le_mul_of_nonneg_right hm1 hwe]
  have aux_sym_2075 : s.N * (14 * (m : ℝ) * (w : ℝ) * ε / s.N) = 14 * (m : ℝ) * (w : ℝ) * ε := by
    field_simp
  refine le_of_mul_le_mul_left ?_ hN
  rw [mul_add, aux_sym_2075]
  have hrw : s.N * (((r.pl.map fun f => dp r.z f.ϖ * f.g).sum - r.γ) *
      AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o))) =
      ((r.pl.map fun f => dp r.z f.ϖ * f.g).sum * s.N - r.γ * s.N) *
      AuxStruct315.rel (L.ev T true r.S) (L.ev T false (r.K T.o)) := by ring
  rw [hrw]
  linarith

end aux_sym_5167.E.AuxNs3967
