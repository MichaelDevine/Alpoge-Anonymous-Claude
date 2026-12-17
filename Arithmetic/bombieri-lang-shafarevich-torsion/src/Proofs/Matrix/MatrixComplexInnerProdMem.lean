import Proofs.Matrix.MatrixFinrankSubmoduleDefs
import Proofs.Matrix.MatrixLinearMapComplexLe
set_option autoImplicit false
noncomputable section
open Filter Topology Asymptotics UniformSpace Complex
open Matrix hiding vec
open scoped InnerProductSpace
open aux_sym_4033 aux_sym_4033.aux_sym_8701
namespace aux_sym_7646.aux_sym_8701
open AuxNs1780
namespace AuxNs6644
variable {S S₀ : Type} [NormedAddCommGroup S] [InnerProductSpace ℂ S] [NormedAddCommGroup S₀] [InnerProductSpace ℂ S₀] {P : AuxNs1780 S} {P₀ : AuxNs1780 S₀}

theorem aux_sym_1412 (P : AuxNs1780 S) : P.N ∈ P.aux_sym_299 := Algebra.subset_adjoin (.inl rfl)

theorem aux_decl_25 (h : P.AuxNs6412) (u a z c : Completion S) (h1 : AuxNs6770 P.d u a) (h2 : AuxNs6770 P.d z c) : ⟪a, P.σ.completion z⟫_ℂ = -⟪u, P.σ.completion c⟫_ℂ :=
  h1.elim fun _ p => h2.elim fun _ q => aux_sym_8686 P.σ P.d h.aux_sym_9194 p.1 p.2 q.1 q.2

theorem aux_sym_1814 {e : S →L[ℂ] S₀} {e' : S₀ →L[ℂ] S} (h : P.ComplexStruct P₀ e e') {y y' : S →L[ℂ] S} (a : ∀ u w, P.Q (y u) w = P.Q u (y' w)) (u w : S₀) :
    ⟪aux_decl_454 e e' y u, P₀.σ w⟫_ℂ = ⟪u, P₀.σ (aux_decl_454 e e' y' w)⟫_ℂ := by
  have p := h.Q (y (e' u)) (e' w)
  have q := h.Q (e' u) (y' (e' w))
  rw [h.right] at p q
  exact p.trans ((a _ _).trans q.symm)

theorem aux_sym_4901 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) {y : S →L[ℂ] S} {C a : ℝ} (h : ‖y‖ ≤ C * a) : ‖aux_decl_454 e e' y‖ ≤ ‖e‖ * C * ‖e'‖ * a :=
  (e.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left ((y.opNorm_comp_le e').trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _)).trans_eq (by ring))

theorem aux_eq_lem_1350 (e : S →L[ℂ] S₀) (e' : S₀ →L[ℂ] S) (y y' : S →L[ℂ] S) : aux_decl_454 e e' (y + y') = aux_decl_454 e e' y + aux_decl_454 e e' y' :=
  ContinuousLinearMap.ext fun u => map_add e (y (e' u)) (y' (e' u))

theorem aux_sym_62 (aux_sym_5736 : normDef_6) (aux_sym_2765 : finrankComplexNormDef_3) (h : P.auxDef_9438) {r : ℕ} {b : Fin r → Completion S} (f : P.AuxNs564 b) :
    auxDef_10385 b P.T = auxDef_10385 b P.N + I • (auxDef_10385 b P.L - auxDef_10385 b P.Λ) ∧ star (auxDef_10385 b P.T) = auxDef_10385 b P.T ∧ auxDef_10385 b P.σ = (auxDef_10385 b P.σ)ᴴ ∧ auxDef_10385 b P.σ * auxDef_10385 b P.σ = 1 ∧
    Commute (auxDef_10385 b P.N) (auxDef_10385 b P.L - auxDef_10385 b P.Λ) ∧ (∀ y c, aux_sym_7418 P.N y c → auxDef_10385 b P.N * auxDef_10385 b y - auxDef_10385 b y * auxDef_10385 b P.N = c • auxDef_10385 b y) ∧
    (∀ y y' : S →L[ℂ] S, (∀ u w, P.Q (y u) w = P.Q u (y' w)) → auxDef_10385 b y' = auxDef_10385 b P.σ * (auxDef_10385 b y)ᴴ * auxDef_10385 b P.σ) ∧
    ∃ y ∈ P.aux_sym_299, ∀ u w, P.Q (y u) w = P.Q u (P.N w) := by
  obtain ⟨-, m1, aux_sym_1112, aux_sym_9946, -⟩ := aux_sym_2765 S P h r b f
  obtain ⟨-, -, -, aux_sym_5336, aux_sym_5555, aux_sym_3657, -⟩ := aux_sym_5736 S P h.1
  have e : auxDef_10385 b P.T = auxDef_10385 b P.N + I • (auxDef_10385 b P.L - auxDef_10385 b P.Λ) := by rw [AuxNs1780.T, map_add, map_smul, map_sub]
  have aux_sym_9323 : ∀ w, P.σ (P.σ w) = w := fun w => congrArg (fun y : S →L[ℂ] S => y w) aux_sym_5555
  have s2 : auxDef_10385 b P.σ * auxDef_10385 b P.σ = 1 := by rw [← ((aux_sym_1112 _ aux_sym_3657).1 P.σ).1, aux_sym_5555, m1]
  have cm : ∀ y, Commute P.N y → Commute (auxDef_10385 b P.N) (auxDef_10385 b y) := fun y c => by
    show _ * _ = _ * _
    rw [← ((aux_sym_1112 _ (aux_sym_1412 P)).1 y).1, ← ((aux_sym_1112 _ (aux_sym_1412 P)).1 y).2, c.eq]
  refine ⟨e, ?_, aux_sym_9946 _ _ aux_sym_5336, s2, (cm _ h.1.aux_sym_1420).sub_right (cm _ h.1.aux_sym_6417), fun y c w => ?_, fun y y' a => aux_sym_4255 s2 ?_, P.σ * P.N * P.σ, mul_mem (mul_mem aux_sym_3657 (aux_sym_1412 P)) aux_sym_3657, fun u w => ?_⟩
  · rw [e]
    exact aux_sym_8293 (aux_sym_9946 _ _ h.1.fld_627) (aux_sym_9946 _ _ h.1.fld_244)
  · rw [← ((aux_sym_1112 _ (aux_sym_1412 P)).1 y).1, ← ((aux_sym_1112 _ (aux_sym_1412 P)).1 y).2, ← map_sub, show P.N * y - y * P.N = c • y from w, map_smul]
  · rw [← ((aux_sym_1112 _ aux_sym_3657).1 y').1, ← ((aux_sym_1112 _ aux_sym_3657).1 (P.σ * y')).2]
    refine aux_sym_9946 _ _ fun u w => ?_
    have q : ⟪y u, P.σ (P.σ w)⟫_ℂ = ⟪u, P.σ (y' (P.σ w))⟫_ℂ := a u (P.σ w)
    rw [aux_sym_9323] at q
    exact q
  · have aux_sym_1323 : ⟪P.σ (P.N (P.σ u)), P.σ w⟫_ℂ = ⟪P.N (P.σ u), P.σ (P.σ w)⟫_ℂ := aux_sym_5336 _ _
    have aux_sym_1492 : ⟪P.N (P.σ u), w⟫_ℂ = ⟪P.σ u, P.N w⟫_ℂ := h.1.fld_627 _ _
    have aux_sym_4257 : ⟪P.σ u, P.N w⟫_ℂ = ⟪u, P.σ (P.N w)⟫_ℂ := aux_sym_5336 _ _
    rw [aux_sym_9323] at aux_sym_1323
    exact aux_sym_1323.trans (aux_sym_1492.trans aux_sym_4257)
end AuxNs6644
open AuxNs6644

theorem aux_lem_10560 : algHomComplexListDef → normDef_6 → finrankComplexNormDef_3 → auxDef_181 → continuousDef_3 → auxDef_11474 := by
  intro pl aux_sym_5736 aux_sym_2765 tr rc B _ _ _ S₀ _ _ P₀ O S _ _ P x x' e e' r b b₀ F fb aux_sym_1305 θ hθ aux_sym_2926
  have A := fun t (h : t ∈ O) => aux_sym_62 aux_sym_5736 aux_sym_2765 (F.pack t h) (fb t h)
  have M := fun t (h : t ∈ O) => (aux_sym_2765 (S t) (P t) (F.pack t h) r (b t) (fb t h)).2.2.2.2
  have T := fun t (h : t ∈ O) => (tr (S t) (P t) S₀ P₀ (e t) (e' t) r r (b t) b₀ (F.pack t h) F.fld_1002 (F.iso t h) (fb t h) aux_sym_1305).2
  have aux_sym_5653 := rc B S₀ P₀ O S P x x' e e' r b b₀ F fb aux_sym_1305
  have hM : ∀ t ∈ O, matrixLinearMapComplexDef_8 b₀ (b t) (e t) * (auxDef_10385 (b t) (P t).L - auxDef_10385 (b t) (P t).Λ) * matrixLinearMapComplexDef_8 (b t) b₀ (e' t) = auxDef_10385 b₀ P₀.L - auxDef_10385 b₀ P₀.Λ := fun t h => by
    rw [Matrix.mul_sub, Matrix.sub_mul, ((T t h).2.2.2.2.2.2 (F.cls t h)).1, ((T t h).2.2.2.2.2.2 (F.cls t h)).2]
  have D : ∀ s ∈ O, ∀ i j, (fun t => (matrixLinearMapComplexDef_8 b₀ (b t) (e t) * auxDef_10385 (b t) (P t).N * matrixLinearMapComplexDef_8 (b t) b₀ (e' t) - matrixLinearMapComplexDef_8 b₀ (b s) (e s) * auxDef_10385 (b s) (P s).N * matrixLinearMapComplexDef_8 (b s) b₀ (e' s) -
      (2 : ℂ) • (matrixLinearMapComplexDef_8 b₀ (b s) (e s) * (θ s (t - s) + auxDef_10385 (b s) (P s).σ * (θ s (t - s))ᴴ * auxDef_10385 (b s) (P s).σ) * matrixLinearMapComplexDef_8 (b s) b₀ (e' s))) i j) =o[𝓝 s] fun t => t - s := fun s h => by
    obtain ⟨C, hC⟩ := aux_sym_2926 s h
    obtain ⟨y, aux_sym_2778, y2⟩ := (A s h).2.2.2.2.2.2.2
    refine aux_sym_8167 (aux_sym_62 aux_sym_5736 aux_sym_2765 F.fld_1002 aux_sym_1305).2.2.2.1 fun i j => (aux_sym_216 s P₀.σ (fun t => aux_decl_454 (e t) (e' t) (P t).N) (fun v => aux_decl_454 (e s) (e' s) (x s v))
      (fun v => aux_decl_454 (e s) (e' s) (x' s v)) (fun v => aux_decl_454 (e s) (e' s) (x s v + x' s v)) (fun v => aux_eq_lem_1350 _ _ _ _) (rep b₀ (b s) (e s) (e' s) i)
      (fun t => rep b₀ (b t) (e t) (e' t) j) ((aux_sym_5653 j).continuousAt (F.isOpen.mem_nhds h)) (F.deriv s h) (fun v => aux_sym_4901 _ _ (hC v))
      fun v => aux_sym_1814 (F.iso s h) (F.adj s h v)).congr' ?_ .rfl
    filter_upwards [F.isOpen.mem_nhds h] with t ht
    have e1 := (aux_sym_2220 P₀.σ.completion (aux_decl_25 F.fld_1002.1) ((T s h).2.2.2.2.2.1 i).1 ((T t ht).2.2.2.2.2.1 i).1 (((T t ht).2.2.2.2.2.1 j).2 _ (aux_sym_1412 _))).1
    have e2 := (aux_sym_2220 P₀.σ.completion (aux_decl_25 F.fld_1002.1) ((T t ht).2.2.2.2.2.1 j).1 ((T s h).2.2.2.2.2.1 j).1 (((T s h).2.2.2.2.2.1 i).2 _ aux_sym_2778)).2
    rw [complex_eq_lem_585 (aux_sym_1814 (F.iso s h) y2), complex_eq_lem_585 (aux_sym_1814 (F.iso s h) y2)] at e2
    rw [e1, e2, hθ s h, ← (A s h).2.2.2.2.2.2.1 _ _ (F.adj s h (t - s)), ← map_add, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.sub_apply, Matrix.sub_apply,
      Matrix.smul_apply, (T t ht).2.2.2.2.1, (T s h).2.2.2.2.1, (T s h).2.2.2.2.1, aux_sym_828, aux_sym_828, aux_sym_828, smul_eq_mul]
  have W : ∀ s ∈ O, ∀ v, aux_sym_7418 (auxDef_10385 (b s) (P s).T) (θ s v) (-2) := fun s h v => by
    have c := aux_sym_2537 (θ s) (M := auxDef_10385 (b s) (P s).L - auxDef_10385 (b s) (P s).Λ) (T s h).2.1 (by
      filter_upwards [F.isOpen.mem_nhds h] with t ht
      refine Commute.sub_right ?_ (aux_sym_9628 (T s h).2.1 (A s h).2.2.2.2.1)
      rw [hM s h, ← hM t ht]
      exact aux_sym_9628 (T t ht).2.1 (A t ht).2.2.2.2.1) (D s h) v
    rw [(A s h).1]
    refine wt ?_ c
    rw [hθ s h]
    exact (A s h).2.2.2.2.2.1 _ _ (F.wt s h v)
  have fl : ∀ t ∈ O, star (matrixLinearMapComplexDef_8 (b t) b₀ (e' t)) * aux_sym_178 P₀.n (auxDef_10385 (b t) (P t).T) * matrixLinearMapComplexDef_8 (b t) b₀ (e' t) = auxDef_10385 b₀ P₀.σ := fun t h => by
    rw [← (F.iso t h).n_eq, ← (M t h).2.1]
    exact (T t h).2.2.1
  refine ⟨F.isOpen, fun t h => ⟨(F.iso t h).n_eq ▸ (M t h).1, (A t h).2.1⟩, W, fun t h => ⟨(T t h).1, (T t h).2.1⟩, fun s hs t ht => (fl t ht).trans (fl s hs).symm,
    fun s h i j => (D s h i j).congr' ?_ .rfl⟩
  filter_upwards [F.isOpen.mem_nhds h] with t ht
  have q := ((pl _ (P s).n (auxDef_10385 (b s) (P s).T)).2.2.1 (M s h).1).2.2.2.2.2.2.1 _ (W s h (t - s))
  rw [← (M s h).2.1] at q
  rw [aux_sym_191 (A s h).2.2.1 (A s h).2.2.2.1 q.2.2, (A t ht).1, (A s h).1, aux_sym_9828 (hM t ht), aux_sym_9828 (hM s h), add_sub_add_right_eq_sub]

end aux_sym_7646.aux_sym_8701
