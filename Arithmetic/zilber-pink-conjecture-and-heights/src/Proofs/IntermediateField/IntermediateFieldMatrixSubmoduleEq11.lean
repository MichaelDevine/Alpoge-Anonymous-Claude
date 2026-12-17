import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.IntermediateField.IntermediateFieldMatrixSubmoduleEq13

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT.A
open Matrix aux_sym_6671.L aux_sym_6671.Lie Complex
open aux_sym_6671.aux_sym_5183 (aux_sym_3135 aux_sym_9930 matrixDef_318 aux_sym_92 aux_decl_188 aux_sym_5955 AuxStruct23 aux_sym_1951 aux_decl_474 AuxNs34 aux_sym_10369 aux_sym_7833)
open aux_sym_6671.W (aux_sym_816 aux_sym_1372 auxDef_2239)
open aux_sym_6671.aux_sym_10278 (aux_sym_9701)
open aux_sym_4729 (aux_sym_6058 AuxNs4330 aux_sym_1701)
open aux_sym_4729.aux_sym_5021 (aux_sym_8288 aux_sym_9917 aux_sym_556 aux_sym_8800 matrixLinearMapDef_8 aux_sym_7659 aux_sym_10637 aux_sym_2284 sum_mem_of_finset_lem_21 aux_lem_21782 of_matrix_card_lem_8 aux_sym_6691 aux_sym_3013 up aux_lem_32202 aux_iff_lem_965)

section
variable {n r : ℕ} {L : MatrixSumStruct n} {E : IntermediateField ℚ ℂ} {A : Matrix (Fin r) (Fin r) ℤ}
theorem AuxNs2322.aux_decl_622 {e f : Fin r → aux_sym_3583 n ℂ} {c : Fin r → ℂ} (t : AuxNs2322 L E A e f c) (cm : aux_sym_3590 E) (aux_sym_1814 : aux_sym_7490 A ∧ 0 < r) (F : aux_decl_960 L E e f)
    {J : aux_sym_3583 n ℝ} {μ : aux_sym_5908 → Fin r → ℤ} (h : ∀ σ i, B L (aux_sym_135 J) (S σ (e i)) = (I * μ σ i) • S σ (e i)) {U : aux_sym_5898 n}
    (s : Lie.Sub L (aux_sym_13 U)) (m : ∀ σ i, S σ (e i) ∈ aux_sym_13 U) (g : ∀ W, (∀ σ, ∀ x ∈ aux_sym_5737 L e f, S σ x ∈ W) → aux_sym_13 U ≤ W) :
    ∃ P : AuxNs2409 L J E A U, P.aux_sym_142 ∧ P.μ = μ ∧ P.e = e ∧ P.f = f := by
  refine ⟨⟨e, f, c, μ, aux_sym_1814, fun i => ⟨t.e0 i, fun k => ⟨t.aux_sym_5495 i k, t.aux_sym_2417 i k⟩, t.aux_sym_3644 i⟩, fun i j =>
    ⟨(t.he i j).trans (Int.cast_smul_eq_zsmul ℂ _ _), t.aux_sym_2110 i j⟩, h, fun σ i j => ?_, ⟨⟨s, m⟩,
    fun W w => g W fun σ x a => aux_mem_lem_1558 w.1 (fun i => ⟨w.2 σ i, by
      rw [t.AuxNs367]; exact W.smul_mem _ (w.2 _ i)⟩) a⟩, fun W aux_sym_3055 aux_sym_2416 σ i j => (F σ).elim
    (fun p => aux_le_lem_4531 aux_sym_3055 aux_sym_2416 (aux_mem_lem_252 (t.mem_of_complex_lem_135 cm p (aux_mem_lem_1976 i)) (aux_mem_lem_1976 j))) fun p => Set.mem_of_eq_of_mem (p i j).1 W.zero_mem⟩, F, rfl, rfl, rfl⟩
  show B L (S σ (B L (e i) (f i))) (B L (e j) (f j)) = 0
  by_cases p : aux_sym_360 E σ (.refl ℂ)
  · rcases aux_sym_360.aux_sym_105 cm p.symm with k | k
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).congr k]; exact t.aux_sym_260 i j
    · rw [((t.aux_sym_5495 i).aux_sym_1028 (t.aux_sym_2417 i)).conj k, show S aux_sym_4629 (S (.refl ℂ) (B L (e i) (f i))) = _ from t.aux_sym_76 i, map_neg, LinearMap.neg_apply,
        t.aux_sym_260, neg_zero]
  · exact t.aux_sym_1126 F p (aux_mem_lem_252 (aux_mem_lem_1976 i) (aux_mem_lem_1644 i)) (aux_mem_lem_252 (aux_mem_lem_1976 j) (aux_mem_lem_1644 j))
end

variable {D : AuxStruct54} {J : aux_sym_3583 D.n ℝ} {E : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] [DecidableEq ι] {h : ι → ℂ} {ν : aux_sym_5908 → ι → ℤ}
  {𝔪 h_step_6904 : Submodule ℂ (aux_sym_9930 ι)} {ρ : aux_sym_3583 D.n ℂ →ₗ[ℂ] aux_sym_9930 ι} {Φ G : ℕ → ℕ} {N : ℕ}
section
variable (R : aux_sym_3135 D J E h ν 𝔪 ρ) (ln : aux_sym_556 Φ) (b₀ : aux_sym_6058 N) (c₀ : D.n ≤ N) (s₀ : ∀ k, aux_sym_4729.aux_sym_5021.aux_sym_10453 N (ρ (Pi.single k 1)))
include R ln b₀ c₀ s₀
theorem of_complex_lem_554 {x : aux_sym_3583 D.n ℂ} (a : x ∈ aux_sym_10258 E ρ) (v : aux_sym_4729.aux_sym_5021.aux_sym_10453 N (ρ x)) : aux_sym_8288 (Φ N) x := by
  let M : Matrix ({σ : aux_sym_5908 // σ = .refl ℂ ∨ ¬ aux_sym_360 E σ (.refl ℂ)} × ι × ι) (Fin D.n) ℂ :=
    of fun l k => l.1.1.symm (ρ (Pi.single k 1) l.2.1 l.2.2)
  have e : ∀ y l, (M *ᵥ y) l = l.1.1.symm (ρ (S l.1.1 y) l.2.1 l.2.2) := fun y l => by
    rw [sum_eq_of_complex_lem_87, map_sum, mulVec, dotProduct]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [map_mul, mul_comm]
    exact congrArg (· * _) (l.1.1.symm_apply_apply _).symm
  have aux_sym_8367 : aux_sym_8288 N (M *ᵥ x) := fun ⟨⟨σ, p⟩, i, j⟩ => by
    rw [e]
    show aux_sym_1701 N (σ.symm (ρ (S σ x) i j))
    rcases p with rfl | p
    · exact v i j
    · rw [(complex_iff_lem_20.1 a σ).resolve_left p, Matrix.zero_apply, map_zero]
      exact aux_sym_4729.AuxNs924.aux_sym_738 (aux_sym_6691 b₀)
  obtain ⟨y, u, t, -⟩ := ((ln N _ _ M _ ⊤ b₀ ((Fintype.card_fin _).trans_le c₀) (fun l k => aux_sym_2284 l.1.1.symm.toRingHom (s₀ k _ _)) aux_sym_8367).1
    fun _ => ⟨IntermediateField.mem_top, fun _ => IntermediateField.mem_top⟩).2 x rfl
  have k : ∀ σ : aux_sym_5908, σ = .refl ℂ ∨ ¬ aux_sym_360 E σ (.refl ℂ) → ρ (S σ y) = ρ (S σ x) := fun σ p => Matrix.ext fun i j =>
    σ.symm.injective ((e y (⟨σ, p⟩, i, j)).symm.trans ((congrFun u _).trans (e x _)))
  exact aux_eq_lem_1414 R (complex_iff_lem_20.2 fun σ => (em _).imp_right fun p => (k σ (.inr p)).trans ((complex_iff_lem_20.1 a σ).resolve_left p)) a (k _ (.inl rfl)) ▸ t
theorem matrix_iff_lem_12 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (le : h_step_6904 ≤ 𝔪) {N₀ : ℕ} (aux_sym_10007 : aux_sym_9917 N₀ E h ν h_step_6904) (l : N₀ ≤ N) : ∃ (V : aux_sym_5898 D.n) (r : ℕ) (A : Matrix (Fin r) (Fin r) ℤ) (P : AuxNs2409 D.L J E A V), P.aux_sym_142 ∧ Aᵀ = A ∧ 2 ≤ r ∧
    (∃ σ, P.μ σ ≠ 0) ∧ (∀ v, v ∈ aux_sym_13 V ↔ ∀ σ, ρ (S σ v) ∈ h_step_6904) ∧ (∀ x ∈ aux_sym_10258 E ρ, ρ x ∈ h_step_6904 → x ∈ aux_sym_13 V) ∧
      ∀ i, aux_sym_8288 (Φ N) (P.e i) ∧ aux_sym_8288 (Φ N) (P.f i) := by
  have cm := R.mem.2.1
  obtain ⟨r, A, e, c, μ, aux_sym_6713, g1, g2, aux_sym_8244, aux_sym_10718, aux_sym_1654, aux_sym_4651, ⟨aux_sym_421, aux_sym_9160⟩, aux_sym_712⟩ := aux_sym_10007
  choose x x1 aux_sym_9368 using fun i => aux_eq_lem_16310 R (le (aux_sym_9160 i).1)
  choose y aux_sym_2778 y2 using fun i => aux_eq_lem_16310 R (le (aux_sym_9160 i).2)
  have t : AuxNs2322 D.L E A x y c := ⟨fun i => (aux_sym_4651 i).1, fun i z => (aux_sym_4651 i).2.1 (by rw [← aux_sym_9368, z, map_zero]),
    fun i => aux_lem_11485 R a2 (x1 i) (by rw [aux_sym_9368]; exact (aux_sym_4651 i).2.2.1), fun i => aux_lem_11485 R a2 (aux_sym_2778 i) (by rw [y2]; exact fun p q => (aux_sym_4651 i).2.2.1 q p),
    fun i => aux_eq_lem_1414 R (mem_of_complex_lem_77 complex_lem_226 (x1 i)) (Submodule.smul_mem _ _ (aux_sym_2778 i)) (aux_eq_lem_3602 R (by
      rw [map_smul, aux_sym_9368, y2, mul_smul_comm]; exact (aux_sym_4651 i).2.2.2.1)),
    fun i j => aux_eq_lem_1414 R (mem_of_complex_lem_112 R _ (x1 i)) (Submodule.smul_mem _ _ (x1 i)) (by
      rw [eq_of_complex_lem_1024 R, eq_of_complex_lem_1024 R, map_smul, aux_sym_9368, aux_sym_9368, y2, Int.cast_smul_eq_zsmul]; exact ((aux_sym_4651 i).2.2.2.2.2 j).2),
    fun i j d => aux_eq_lem_1414 R (mem_of_complex_lem_112 R _ (aux_sym_2778 j)) (zero_mem _) (by rw [eq_of_complex_lem_1024 R, aux_sym_9368, y2, (((aux_sym_4651 i).2.2.2.2.2 j).1 d).2, sub_self, map_zero])⟩
  have F : ∀ σ, ¬ aux_sym_360 E σ (.refl ℂ) → ∀ u ∈ aux_sym_10258 E ρ, ∀ v ∈ aux_sym_10258 E ρ, B D.L (S σ u) v = 0 := fun σ p u a v b =>
    aux_eq_lem_1414 R (mem_of_complex_lem_112 R _ b) (zero_mem _) (by rw [eq_of_complex_lem_1024 R, (complex_iff_lem_20.1 a σ).resolve_left p]; simp)
  have aux_sym_6682 : Lie.Sub D.L (h_step_6904.comap ρ) := fun u a v b => Submodule.mem_comap.2 (by rw [aux_sym_1028, R.lie]; exact aux_sym_421 _ a _ b)
  have aux_sym_3055 : aux_sym_5737 D.L x y ≤ aux_sym_10258 E ρ := aux_le_lem_4531 (fun u _ v b => mem_of_complex_lem_112 R u b) fun i => ⟨x1 i, aux_sym_2778 i⟩
  have aux_sym_2416 : aux_sym_5737 D.L x y ≤ h_step_6904.comap ρ := aux_le_lem_4531 aux_sym_6682 fun i => ⟨Submodule.mem_comap.2 (by rw [aux_sym_9368]; exact (aux_sym_9160 i).1),
    Submodule.mem_comap.2 (by rw [y2]; exact (aux_sym_9160 i).2)⟩
  have aux_sym_9490 : ∀ u ∈ aux_sym_10258 E ρ, ρ u ∈ h_step_6904 → u ∈ aux_sym_5737 D.L x y := fun u a b => by
    obtain ⟨v, c, d⟩ := aux_sym_712 (a := (aux_sym_5737 D.L x y).map ρ) ⟨by
      rintro _ ⟨u, a, rfl⟩ _ ⟨v, b, rfl⟩
      exact ⟨_, aux_mem_lem_252 a b, eq_of_complex_lem_1024 R u v⟩, fun i => ⟨⟨_, aux_mem_lem_1976 i, aux_sym_9368 i⟩, _, aux_mem_lem_1644 i, y2 i⟩⟩ b
    rwa [← aux_eq_lem_1414 R (aux_sym_3055 c) a d]
  have mv : ∀ v, v ∈ ⨅ σ : aux_sym_5908, (h_step_6904.comap ρ).comap (S σ) ↔ ∀ σ, ρ (S σ v) ∈ h_step_6904 := fun v => by
    simp only [Submodule.mem_iInf, Submodule.mem_comap]
  obtain ⟨V, hV⟩ := aux_sym_6495 a2 fun τ v a => (mv _).2 fun σ => (mv v).1 a (τ.trans σ)
  rw [← hV] at mv
  have aux_sym_4648 : ∀ u ∈ aux_sym_5737 D.L x y, u ∈ aux_sym_13 V := fun u a => (mv u).2 fun σ => (complex_iff_lem_20.1 (aux_sym_3055 a) σ).elim (fun p => aux_sym_2416 (t.mem_of_complex_lem_135 cm p a))
    fun z => by rw [z]; exact zero_mem _
  obtain ⟨P, p1, rfl, rfl, rfl⟩ := t.aux_decl_622 cm ⟨⟨t.two, fun i j d => (((aux_sym_4651 i).2.2.2.2.2 j).1 d).1, ⟨1, fun _ => one_pos, by
      rwa [show diagonal 1 = (1 : Matrix (Fin r) (Fin r) ℤ) from rfl, mul_one]⟩, aux_sym_10718⟩, by omega⟩
    (fun σ => (em _).imp_right fun p i j => ⟨F σ p _ (x1 i) _ (x1 j), F σ p _ (x1 i) _ (aux_sym_2778 j)⟩) (J := J) (μ := μ) (fun σ i => by
      rw [← aux_eq_lem_4214 σ (aux_sym_135 J), ← aux_eq_lem_8101, aux_eq_lem_1414 R (mem_of_complex_lem_112 R (S σ.symm (aux_sym_135 J)) (x1 i)) (Submodule.smul_mem _ (σ.symm (I * μ σ i)) (x1 i)) ((R.aux_sym_4448 σ _).trans (by
        rw [map_smul, aux_sym_9368, (aux_sym_4651 i).2.2.2.2.1, map_mul, map_intCast, mul_smul, Int.cast_smul_eq_zsmul])), eq_of_complex_lem_864, σ.apply_symm_apply])
    (U := V) (fun u a v b => (mv _).2 fun σ => comap_lem_10 aux_sym_6682 σ u ((mv u).1 a σ) v ((mv v).1 b σ)) (fun σ i => aux_mem_lem_754 σ _ (aux_sym_4648 _ (aux_mem_lem_1976 i)))
    fun W a v b => by
      obtain ⟨T, hT⟩ := complex_finset_eq_lem_2 R
      choose u u1 aux_sym_8753 using fun σ : aux_sym_5908 => aux_eq_lem_16310 R (R.ran (S σ.symm v))
      rw [aux_eq_lem_12306 R (x := v) (y := ∑ σ ∈ T, S σ (u σ)) fun τ => ?_]
      · exact sum_mem fun σ _ => a σ _ (aux_sym_9490 _ (u1 σ) (by rw [aux_sym_8753]; exact (mv v).1 b _))
      obtain ⟨σ, -, p, e⟩ := hT τ
      have := eq_zero_of_complex_lem_21 R p (x := S σ.symm v - u σ) (by rw [map_sub, aux_sym_8753, sub_self])
      rwa [map_sub, map_sub, sub_eq_zero, ← e u u1, ← aux_eq_lem_10052 τ σ, aux_eq_lem_4214] at this
  exact ⟨V, r, A, P, p1, g2, g1, aux_sym_1654, mv, fun u a b => aux_sym_4648 u (aux_sym_9490 u a b), fun i =>
    ⟨of_complex_lem_554 R ln b₀ c₀ s₀ (x1 i) (aux_sym_9368 i ▸ (aux_sym_6713 i).mono l), of_complex_lem_554 R ln b₀ c₀ s₀ (aux_sym_2778 i) (y2 i ▸ fun p q => (aux_sym_6713 i).mono l q p)⟩⟩
end

def aux_sym_9407 (J : aux_sym_3583 D.n ℝ) (V : aux_sym_5898 D.n) (H : AuxStruct54) (α : Matrix (Fin D.n) (Fin H.n) ℚ) : Prop := ad D.L ℝ (J - aux_sym_4062 α *ᵥ H.y₀) * aux_sym_4062 α = 0 ∧
  Function.Injective (aux_sym_9701 α).mulVec ∧ (∀ x y, aux_sym_9701 α *ᵥ B H.L x y = B D.L (aux_sym_9701 α *ᵥ x) (aux_sym_9701 α *ᵥ y)) ∧
    (∀ y, aux_sym_9701 α *ᵥ B H.L (aux_sym_135 H.y₀) y = B D.L (aux_sym_135 J) (aux_sym_9701 α *ᵥ y)) ∧ ∀ v, v ∈ aux_sym_13 V ↔ ∃ x, aux_sym_9701 α *ᵥ x = v
section
variable {V : aux_sym_5898 D.n} {H H' : AuxStruct54} {α : Matrix (Fin D.n) (Fin H.n) ℚ}
theorem eq_of_matrix_lem_44 {n m : ℕ} (φ : Matrix (Fin n) (Fin m) ℤ) : aux_sym_10798 φ = aux_sym_9701 (φ.map Int.cast) ∧ aux_sym_833 φ = aux_sym_4062 (φ.map Int.cast) :=
  ⟨Matrix.ext fun _ _ => (Rat.cast_intCast _).symm, Matrix.ext fun _ _ => (Rat.cast_intCast _).symm⟩
theorem aux_sym_10961 {r A} (aux_sym_5952 : J ∈ aux_sym_8060 D.L) (P : AuxNs2409 D.L J E (r := r) A V) : ∃ H α, aux_sym_9407 J V H α := by
  obtain ⟨m, L', φ, J', h', ⟨-, z, -⟩, k⟩ := matrix_iff_lem aux_sym_5952 P
  rw [(eq_of_matrix_lem_44 φ).1] at k
  rw [(eq_of_matrix_lem_44 φ).2] at z
  exact ⟨⟨m, L', J', h'⟩, _, z, k⟩
theorem aux_sym_332 (inj : Function.Injective (aux_sym_9701 α).mulVec) : α.rank = H.n :=
  (LinearMap.finrank_range_of_inj (f := α.mulVecLin) fun x y e => aux_lem_29068 (inj ((aux_eq_lem_8500 α x).symm.trans
    ((congrArg aux_decl_38 e).trans (aux_eq_lem_8500 α y))))).trans (Module.finrank_fin_fun ℚ)
theorem aux_sym_2211 (hm : ∀ x y, aux_sym_9701 α *ᵥ B H.L x y = B D.L (aux_sym_9701 α *ᵥ x) (aux_sym_9701 α *ᵥ y)) (x) : α * ad H.L ℚ x = ad D.L ℚ (α *ᵥ x) * α :=
  ext_iff_mulVec.2 fun y => aux_lem_29068 (by simp only [← mulVec_mulVec, aux_eq_lem_12169, aux_eq_lem_8500 α, hm])
theorem aux_sym_9407.aux_sym_4391 (e : aux_sym_9407 J V H α) : LinearMap.range α.mulVecLin = V := by
  refine Submodule.ext fun x => ⟨fun ⟨y, a⟩ => aux_iff_lem_1369.1 (aux_lem_1289.1 ((e.2.2.2.2 _).2 ⟨aux_decl_38 y, (aux_eq_lem_8500 α y).symm.trans (congrArg aux_decl_38 a)⟩)),
    fun a => aux_iff_lem_1369.1 (aux_lem_1289.1 ?_)⟩
  obtain ⟨w, b⟩ := (e.2.2.2.2 _).1 (aux_lem_1289.2 (aux_sym_7515 a))
  rw [← b]
  refine aux_lem_3956.2 fun f => ⟨f ∘ w, funext fun i => ?_⟩
  show ∑ j, α i j * f (w j) = f (∑ j, (α i j : ℂ) * w j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => ((congrArg f (Rat.smul_def (α i j) (w j)).symm).trans (f.map_smul _ _)).symm
theorem aux_sym_9407.aux_sym_8472 (e : aux_sym_9407 J V H α) {β : Matrix (Fin H.n) (Fin H'.n) ℚ} {β' : Matrix (Fin H'.n) (Fin H.n) ℚ} (i : H'.AuxNs199 H β) (u : β * β' = 1)
    (v : β' * β = 1) (w : aux_sym_816 β H'.y₀ = H.y₀) : aux_sym_9407 J V H' (α * β) := by
  obtain ⟨z, inj, hm, hj, aux_sym_5923⟩ := e
  have mm : ∀ {a b c} (s : Matrix (Fin a) (Fin b) ℚ) (t : Matrix (Fin b) (Fin c) ℚ) x, aux_sym_9701 (s * t) *ᵥ x = aux_sym_9701 s *ᵥ aux_sym_9701 t *ᵥ x := fun s t x =>
    (congrArg (· *ᵥ x) (Top.U.eq_of_matrix_lem_643 (R := ℂ) s t)).trans (mulVec_mulVec _ _ _).symm
  have o : ∀ {a} x, aux_sym_9701 (1 : aux_sym_5046 a ℚ) *ᵥ x = x := fun x => (congrArg (· *ᵥ x) (Top.U.aux_eq_lem_9661 (R := ℂ))).trans (one_mulVec x)
  have hβ : ∀ x y, aux_sym_9701 β *ᵥ B H'.L x y = B H.L (aux_sym_9701 β *ᵥ x) (aux_sym_9701 β *ᵥ y) := (Top.U.aux_sym_10518.aux_decl_221 ℂ i.2.2.1).aux_sym_1028
  refine ⟨?_, fun x y k => ?_, fun x y => by rw [mm, mm, mm, hβ, hm], fun y => by rw [mm, mm, hβ, ← aux_eq_lem_7715, w, hj],
    fun x => (aux_sym_5923 x).trans ⟨fun ⟨y, k⟩ => ⟨aux_sym_9701 β' *ᵥ y, by rw [← mm, Matrix.mul_assoc, u, Matrix.mul_one, k]⟩, fun ⟨y, k⟩ => ⟨_, (mm _ _ _).symm.trans k⟩⟩⟩
  · rw [aux_eq_lem_15563, ← mulVec_mulVec, show aux_sym_4062 β *ᵥ H'.y₀ = H.y₀ from w, ← Matrix.mul_assoc, z, Matrix.zero_mul]
  · rw [← o x, ← o y, ← v, mm, mm, inj ((mm _ _ _).symm.trans (k.trans (mm _ _ _)))]
end

theorem aux_sym_6682 (a2 : aux_sym_9078.F.ringHomSubfieldComplexDef_3) (hG : aux_sym_10637 Φ G) (ln : aux_sym_556 Φ) (pj : aux_sym_8800 Φ) (aux_sym_6786 : matrixLinearMapDef_8 Φ) : aux_sym_7659 G := by
  intro D J E ι _ _ h ν 𝔪 ρ R N h_step_6904 U t ⟨s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813⟩ l aux_sym_10007 a i j aux_sym_8675
  have g := hG.1
  have b₀ := s1.1
  have aux_sym_5952 := aux_sym_10142 R.mem.1
  obtain ⟨V, r₀, A₀, P, -, -, -, -, mv, aux_sym_4565, sp⟩ := matrix_iff_lem_12 R ln b₀ s1.2.1.1 aux_sym_4813 a2 l.aux_sym_10448.2.1 aux_sym_10007 le_rfl
  obtain ⟨H₀, α₀, e₀⟩ := aux_sym_10961 aux_sym_5952 P
  obtain ⟨H, β, β', φ, aux_sym_7635, -, aux_sym_5959, aux_sym_6145, aux_sym_8537, t1, t2, aux_sym_5270, -⟩ := aux_sym_6786 D H₀ (Φ^[2] N) α₀ J ((aux_iff_lem_965.1 s1).1.mono (up g N 0 2)) (aux_sym_332 e₀.2.1) (aux_sym_2211 e₀.2.2.1)
    (e₀.aux_sym_4391 ▸ (pj D _ J E _ _ V P ((aux_iff_lem_965.1 s1).1.mono (up g N 0 1)) R.mem.1 R.mem.2.1 ⟨aux_sym_7098.mono (up g N 0 1), sp⟩).2.2.1)
    (s2.mono (up g N 0 2)) e₀.1
  obtain ⟨z, inj, hm, hj, aux_sym_5923⟩ := e₀.aux_sym_8472 aux_sym_7635 aux_sym_5959 aux_sym_6145 aux_sym_8537
  obtain ⟨aux_sym_5336, aux_sym_5555⟩ := eq_of_matrix_lem_44 φ
  rw [aux_sym_5270] at aux_sym_5336 aux_sym_5555
  generalize α₀ * β = α at *
  have aux_sym_4182 : H.y₀ ∈ aux_sym_94 H.L H.y₀ := mem_connectedComponentIn H.mem
  have R' : aux_sym_3135 H H.y₀ E h ν h_step_6904 (ρ ∘ₗ (aux_sym_9701 α).mulVecLin) := ⟨⟨aux_sym_4182, R.mem.2.1, l.aux_sym_10448.1, R.mem.2.2.2⟩,
    fun x y => (congrArg ρ (hm x y)).trans (eq_of_complex_lem_1024 R _ _), fun k => aux_lem_13452 R (x := aux_sym_9701 α *ᵥ Pi.single k 1) (by
      rw [← aux_eq_lem_8533, ← aux_eq_lem_8500]; exact aux_lem_20939 _), fun x => by have := aux_lem_25425 R (aux_sym_9701 α *ᵥ x); rwa [eq_of_complex_lem_255] at this,
    fun x b => inj ((R.inj _ fun σ => (congrArg ρ (eq_of_complex_lem_255 α σ x)).trans (b σ)).trans (mulVec_zero _).symm),
    fun x => (mv _).1 ((aux_sym_5923 _).2 ⟨x, rfl⟩) (.refl ℂ), fun X b => by
      obtain ⟨x, c, rfl⟩ := aux_eq_lem_16310 R (l.aux_sym_10448.2.1 b)
      obtain ⟨x, rfl⟩ := (aux_sym_5923 x).1 (aux_sym_4565 x c b)
      exact ⟨x, rfl, fun σ => (complex_iff_lem_20.1 c σ).imp_right (congrArg ρ (eq_of_complex_lem_255 α σ x)).symm.trans⟩, fun σ x => by
      have := of_complex_lem_863 R σ (aux_sym_9701 α *ᵥ S σ x)
      rwa [← hj, eq_of_complex_lem_255, eq_of_complex_lem_255, aux_eq_lem_8101, aux_eq_lem_4070] at this⟩
  have sα : AuxNs4330 (Φ^[3] N) α := aux_sym_5270 ▸ t2.map (Int.castRingHom ℚ)
  have h_step_24769 : ∀ k, aux_sym_4729.aux_sym_5021.aux_sym_10453 (Φ^[4] N) ((ρ ∘ₗ (aux_sym_9701 α).mulVecLin) (Pi.single k 1)) := fun k p q =>
    (sum_eq_of_complex_lem_87 (ρ := ρ) (aux_sym_9701 α *ᵥ Pi.single k 1) p q).symm ▸ sum_mem_of_finset_lem_21 g (aux_sym_3013 g b₀ 3) ((Finset.card_fin _).trans_le (s1.2.1.1.trans (up g N 0 3)))
      (fun u => mulVec_single_one (aux_sym_9701 α) k ▸ aux_sym_2284 (Rat.castHom ℂ) (sα u k)) fun u => (aux_sym_4813 u).mono (up g N 0 3) p q
  obtain ⟨V', r, A, P', p1, p2, aux_sym_838, ⟨σ₀, aux_sym_2364⟩, h_step_56152, -, h_step_34343⟩ :=
    matrix_iff_lem_12 R' ln (aux_sym_3013 g b₀ 4) (t1.2.1.1.trans (up g N 3 4)) h_step_24769 a2 le_rfl aux_sym_10007 (up g N 0 4)
  obtain rfl : V' = ⊤ := eq_top_iff.2 fun x _ => aux_iff_lem_1369.1 (aux_lem_1289.1 ((h_step_56152 _).2 fun σ => R'.ran _))
  obtain ⟨q, q0, hq⟩ := aux_sym_177 P' (φ := φ) (aux_sym_5336 ▸ inj) (aux_sym_5336 ▸ hm)
  rw [aux_sym_5555] at hq
  have im := aux_eq_lem_14501 aux_sym_5952 H.mem (Φ := aux_sym_4062 α) (fun x y e => aux_injective_lem_170 (inj ((aux_eq_lem_7715 α x).symm.trans ((congrArg aux_sym_135 e).trans (aux_eq_lem_7715 α y)))))
    (Top.U.aux_sym_10518.aux_decl_221 ℝ (aux_sym_2211 hm)) z (Rat.cast_pos.2 q0) (hq.trans (Rat.cast_smul_eq_qsmul ℝ _ _).symm) (V := aux_sym_4713 V) fun x =>
    ⟨fun b => ((aux_sym_5923 _).1 (aux_lem_1289.2 b)).elim fun w e => (aux_lem_29 (x := w) (inj (by rw [← eq_of_complex_lem_255, e, aux_eq_lem_7416]))).imp fun y f =>
      aux_injective_lem_170 ((aux_eq_lem_7715 α y).trans (by rw [f, e])), fun ⟨y, e⟩ => aux_lem_1289.1 ((aux_sym_5923 _).2 ⟨aux_sym_135 y, (aux_eq_lem_7715 α y).symm.trans (congrArg aux_sym_135 e)⟩)⟩
  have aux_sym_4181 := aux_lem_32202 (hG.aux_sym_333 N 3) t1
  have aux_sym_4639 := aux_sym_7098.mono (hG.aux_sym_333 N 0)
  have aux_sym_8248 : ∀ (ω : aux_sym_5046 D.n ℚ) (ω' : aux_sym_5046 H.n ℚ) (f : ℂ), (∀ x, ρ (aux_sym_9701 ω *ᵥ x) = f • ρ x) →
      (∀ x, ρ (aux_sym_9701 α *ᵥ aux_sym_9701 ω' *ᵥ x) = f • ρ (aux_sym_9701 α *ᵥ x)) → ω * α = α * ω' := fun ω ω' f b c =>
    ext_iff_mulVec.2 fun v => aux_lem_29068 (aux_eq_lem_12306 R fun σ => by simp only [← mulVec_mulVec, aux_eq_lem_8500, eq_of_complex_lem_255, b, c])
  have qs : ∀ {k} (q : ℚ) (x : aux_sym_3583 k ℂ), aux_sym_9701 (q • 1 : aux_sym_5046 k ℚ) *ᵥ x = (q : ℂ) • x := fun q => eq_of_linear_map_complex_lem_8 (f := mulVecLin _)
    (g := (q : ℂ) • .id) fun v => (aux_eq_lem_8500 _ v).symm.trans (by rw [smul_mulVec, one_mulVec]; exact funext fun _ => Rat.cast_mul _ _)
  refine ⟨H, α, J - aux_sym_816 α H.y₀, H.y₀, ⟨⟨⟨⟨fun (b : H.y₀ = 0) => aux_sym_2364 (funext fun k => ?_), (Top.U.aux_lem_20427 P' H.mem).2⟩,
    aux_sym_332 inj, fun x => ⟨aux_sym_2211 hm x, by rw [← eq_of_matrix_lem_481, mulVec_mulVec]; erw [z]; exact zero_mulVec _⟩⟩,
    (Set.image_congr fun y _ => ?_).trans (im.trans (aux_eq_lem_6595 R l a i j mv P.gen.1.1 fun v b => ?_)), ⟨fun ω b => ?_, fun ω b => ?_⟩,
    q, q0, Matrix.ext fun u v => Rat.cast_injective (α := ℝ) ?_⟩, aux_sym_4181, aux_sym_4729.aux_sym_5021.aux_sym_10453.mono (hG.aux_sym_333 N 3) sα,
    aux_sym_8288.mono (R := Φ (Φ^[4] N)) (hG.aux_sym_333 N 5) fun u => aux_lem_21782 g (aux_sym_3013 g b₀ 4) (s2.mono (up g N 0 4) u) (of_matrix_card_lem_8 g (aux_sym_3013 g b₀ 3) ((Fintype.card_fin _).trans_le t1.2.1.1)
      (aux_sym_4729.aux_sym_5021.aux_sym_10453.map (Rat.castHom ℝ) sα) (aux_iff_lem_965.1 t1).2 u)⟩, add_sub_cancel _ _, ?_,
    ⟨aux_sym_4181, H.y₀, aux_sym_4182, E, r, A, P', R.mem.2.1, p1, p2, aux_sym_838, aux_sym_4639, fun u => (h_step_34343 u).imp (.mono (hG.aux_sym_333 N 5)) (.mono (hG.aux_sym_333 N 5))⟩, R',
    aux_sym_4181, (aux_iff_lem_965.1 aux_sym_4181).2, aux_sym_4639, aux_sym_9858.trans (hG.aux_sym_333 N 0), fun k => (h_step_24769 k).mono (hG.aux_sym_333 N 4)⟩
  · refine aux_eq_lem_5759 (x := S σ₀ (P'.e k)) ?_ (aux_ne_zero_lem_852 ((aux_sym_9805 P').e0 k))
    rw [← aux_sym_4448, show aux_sym_135 H.y₀ = 0 from congrArg aux_sym_135 b]; simp
  · rw [mulVec_sub, add_sub, add_sub, add_comm]; rfl
  · obtain ⟨x, rfl⟩ := (aux_sym_5923 v).1 b
    exact (aux_sym_5923 _).2 ⟨_, hj x⟩
  · obtain ⟨f, c, d, e⟩ := aux_eq_lem_13633 R b
    exact (aux_lem_9395 R' a2 c d).imp fun ω' g => ⟨g.1, aux_sym_8248 ω ω' f e g.2⟩
  · obtain ⟨f, c, d, e⟩ := aux_eq_lem_13633 R' b
    exact (aux_lem_9395 R a2 c d).imp fun ω' g => ⟨g.1, aux_sym_8248 ω' ω f g.2 e⟩
  · simpa [mul_apply, aux_sym_9261, aux_sym_4062, Rat.smul_def] using congrFun (congrFun hq u) v
  · obtain ⟨ω, b, nb⟩ := aux_sym_8675
    obtain ⟨f, c, d, e⟩ := aux_eq_lem_13633 R b
    obtain ⟨v, aux_sym_6589⟩ := aux_sym_3787 R'
    refine (aux_lem_9395 R' a2 c d).imp fun ω' g => ⟨g.1, fun q u => nb q (ext_iff_mulVec.2 fun w => aux_lem_29068 (aux_eq_lem_12306 R fun σ => ?_))⟩
    have := g.2 (aux_decl_38 v)
    rw [u, qs, map_smul] at this
    rw [aux_eq_lem_8500, aux_eq_lem_8500, eq_of_complex_lem_255, eq_of_complex_lem_255, e, qs, map_smul, smul_left_injective ℂ aux_sym_6589 this]

end aux_sym_6671.LT.A
