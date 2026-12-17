import Proofs.Polynomial.PolyMatrixFinrankEq4
import Proofs.Matrix.MatrixMod35
import Proofs.IntermediateField.IntermediateFieldMvpolyMatrixEq21
import Proofs.MvPolynomial.MvpolyMatrixFinrank43

set_option autoImplicit false
noncomputable section
namespace AuxNs1671.T
open Matrix Complex aux_sym_6671 aux_sym_6671.L aux_sym_6671.aux_sym_2902 aux_sym_6671.aux_sym_2902.aux_sym_6279 aux_sym_2832.LT.AuxNs4376 AuxNs6218
open aux_sym_9078 (AuxNs196 aux_sym_3628)
open aux_sym_2832 (aux_sym_2836 aux_sym_10858 aux_decl_215 aux_sym_9204 aux_sym_161)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r M : ℕ} {𝔲 : aux_sym_2832.Sub r}

def aux_sym_8753 (𝔲 : aux_sym_2832.Sub r) : aux_sym_2832.Sub (r + r) := (𝔲.prod 𝔲).map (aux_sym_6869 ℚ finSumFinEquiv).toLinearMap
theorem aux_mem_lem_428 (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) : ∀ S ∈ aux_sym_8753 𝔲, S.IsSymm := by
  rintro _ ⟨S, ⟨u, v⟩, rfl⟩
  exact (IsSymm.fromBlocks (aux_sym_4960 _ u) transpose_zero (aux_sym_4960 _ v)).submatrix _
theorem complex_iff_lem_75 {S : aux_sym_3628 (r + r)} : S ∈ aux_sym_9204 ℂ (aux_sym_8753 𝔲) ↔ ∃ P ∈ aux_sym_9204 ℂ 𝔲, ∃ Q ∈ aux_sym_9204 ℂ 𝔲, S = aux_sym_6869 ℂ finSumFinEquiv (P, Q) := ⟨fun h => by
  obtain ⟨P, u, rfl⟩ := (Submodule.span_le (p := ((aux_sym_9204 ℂ 𝔲).prod (aux_sym_9204 ℂ 𝔲)).map (aux_sym_6869 ℂ finSumFinEquiv).toLinearMap)).2 (by
    rintro _ ⟨_, ⟨S, ⟨u, v⟩, rfl⟩, rfl⟩
    exact ⟨(_, _), ⟨Submodule.subset_span ⟨_, u, rfl⟩, Submodule.subset_span ⟨_, v, rfl⟩⟩, (aux_eq_lem_7659 S _ Rat.cast_zero).symm⟩) h
  exact ⟨_, u.1, _, u.2, rfl⟩, by
  rintro ⟨P, u, Q, v, rfl⟩
  exact aux_sym_2832.aux_sym_1764.aux_sym_1381.2 fun f => ⟨(_, _), ⟨aux_sym_2832.aux_sym_1764.aux_sym_1381.1 u f, aux_sym_2832.aux_sym_1764.aux_sym_1381.1 v f⟩, (aux_eq_lem_7659 (P, Q) _ f.map_zero).symm⟩⟩
theorem complex_eq_lem_76 (P Q : aux_sym_3628 r) : aux_sym_161 (g + g) (aux_sym_6869 ℂ finSumFinEquiv (P, Q)) = aux_sym_2836 (aux_sym_161 g P) (aux_sym_161 g Q) := by
  ext a b
  obtain ⟨a, rfl⟩ := (aux_sym_2832.aux_sym_6586 g r g r).surjective a
  obtain ⟨b, rfl⟩ := (aux_sym_2832.aux_sym_6586 g r g r).surjective b
  rw [aux_sym_2836, reindex_apply, submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rcases a with a | a <;> rcases b with b | b <;> obtain ⟨a | a, rfl⟩ := finSumFinEquiv.surjective a <;>
    obtain ⟨b | b, rfl⟩ := finSumFinEquiv.surjective b <;>
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, aux_eq_lem_6045, aux_eq_lem_12046, aux_eq_lem_16402, aux_eq_lem_8353, aux_sym_161, aux_eq_lem_16168, reindex_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, Matrix.zero_apply]
section
variable (l : aux_sym_2832.aux_sym_3875) (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm) {T T' : aux_sym_3628 (g + r)} (h : T ∈ aux_sym_10858 g r)
include l aux_sym_4960 h
theorem aux_iff_lem_1302 (h' : T' ∈ aux_sym_10858 g r) {Y} : Y ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 (g + g) (aux_sym_8753 𝔲)) (aux_sym_2836 T T') ↔
    ∃ Z ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T, ∃ Z' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T', Y = aux_sym_2836 Z Z' := by
  rw [aux_sym_2832.C.aux_lem_8873 l (aux_mem_lem_428 aux_sym_4960) ((aux_iff_lem_1123 _ _).2 ⟨h, h'⟩), aux_sym_2832.C.aux_lem_8873 l aux_sym_4960 h, aux_sym_2832.C.aux_lem_8873 l aux_sym_4960 h']
  constructor
  · rintro ⟨S, s, rfl⟩
    obtain ⟨P, u, Q, v, rfl⟩ := complex_iff_lem_75.1 s
    exact ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, by rw [complex_eq_lem_76, aux_eq_lem_9270]⟩
  · rintro ⟨_, ⟨P, u, rfl⟩, _, ⟨Q, v, rfl⟩, rfl⟩
    exact ⟨_, complex_iff_lem_75.2 ⟨P, u, Q, v, rfl⟩, by rw [complex_eq_lem_76, aux_eq_lem_9270]⟩
theorem aux_lem_1206 {𝔨 : aux_sym_9078.Lie (g + r)} (s : aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T ⊆ aux_sym_2832.aux_sym_179 𝔨 T) : aux_decl_215 g 𝔲 ≤ 𝔨 := fun A a => by
  obtain ⟨S, u, rfl⟩ := ((l.aux_sym_1008 g r).2.2.1 𝔲 A).1 a
  obtain ⟨m, w⟩ := s ((aux_sym_2832.C.aux_lem_8873 l aux_sym_4960 h).ge ⟨_, Submodule.subset_span ⟨S, u, rfl⟩, rfl⟩)
  obtain ⟨-, b, -, c⟩ := (l.fld_558 g r).1 T h
  obtain ⟨-, c1, c2, aux_sym_10146, -⟩ := (l.fld_558 g r).2.1 (aux_sym_2832.aux_sym_358 T) h.2 (aux_sym_2832.aux_sym_4028 T) _ (b.add ((aux_sym_4960 S u).map (Rat.cast : ℚ → ℂ)))
  rw [← c] at c1 c2 aux_sym_10146
  have e : aux_sym_2832.aux_sym_8744 (T + aux_sym_161 g (S.map Rat.cast)) = aux_sym_2832.aux_sym_8744 T + (2 * I) • aux_sym_2832.toC (aux_sym_2832.aux_sym_241 0 0 0 S) := by
    rw [(l.aux_sym_8447 g r _ m).2.2.1, (l.aux_sym_8447 g r _ h).2.2.1, c1, c2, aux_sym_10146, show aux_sym_2832.toC _ = _ from aux_sym_2832.aux_sym_2962.aux_eq_lem_12282 (Rat.castHom ℂ) _ _ _ _,
      ((l.aux_sym_1008 g r).1 ℂ _ _ _ _ _ _ _ _ _).1, map_zero, Matrix.map_zero _ (map_zero _), Matrix.map_zero _ (map_zero _), mul_zero, smul_zero,
      smul_zero, add_zero, add_zero, add_zero, smul_add, add_sub_right_comm]
    rfl
  rw [e, add_sub_cancel_left, Submodule.smul_mem_iff _ (mul_ne_zero two_ne_zero I_ne_zero)] at w
  obtain ⟨f, hf⟩ := (Algebra.linearMap ℚ ℂ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (algebraMap ℚ ℂ).injective)
  convert aux_sym_2832.AuxNs5361.aux_lem_3956.1 w f using 1
  exact Matrix.ext fun i j => (LinearMap.congr_fun hf _).symm
end

variable {B : AuxNs6218 g} {B₂ : AuxNs6218 (g + g)} (e : Fin B.D.n ⊕ Fin B.D.n ≃ Fin B₂.D.n)
abbrev aux_sym_4775 (p z : B.P r) : B₂.P (r + r) := (aux_sym_2836 p.1 z.1, aux_sym_297 e p.2 z.2)
variable {e} (a : AuxStruct182) (y : AuxStruct119) (aux_sym_9551 : auxDef_688 e) {p z : B.P r} {l : B₂.L (r + r)}
include aux_sym_9551
theorem aux_lem_21984 : aux_sym_4775 e p z ∈ B₂.X (r + r) ↔ p ∈ B.X r ∧ z ∈ B.X r := (and_congr (aux_iff_lem_1123 _ _) (aux_sym_9551.2.1 _ _)).trans and_and_and_comm
theorem aux_mem_lem_1261 (h : aux_sym_7570 l (aux_sym_4775 e p z)) : p ∈ B.X r ∧ z ∈ B.X r := (aux_lem_21984 aux_sym_9551).1 ⟨h.1.1, (aux_lem_4089 B₂ h.1.1).1 h.2.1⟩
include a
theorem aux_sym_4175 {E₂ : AuxStruct54} {e₂} (p₂ : auxDef_688 (E := E₂) e₂) (s : B₂.E.Sub l.2) : ∃ G, ∀ p z, aux_sym_7570 l (aux_sym_4775 e p z) ↔ AuxNs21 B B e₂ l.1 G p z := by
  obtain ⟨b, -, m⟩ := AuxNs2056.eq_of_linear_map_lem_29 B.aux_sym_10830
  obtain ⟨b₂, -, m₂⟩ := AuxNs2056.eq_of_linear_map_lem_29 B₂.aux_sym_10830
  obtain ⟨Λ, h⟩ := aux_exists_lem_402 aux_sym_9551 p₂ m m m₂
  refine ⟨l.2.comap (Λ.map Int.cast).mulVecLin, fun p z => and_congr_right fun u => ?_⟩
  obtain ⟨m1, aux_sym_1112⟩ := (aux_iff_lem_1123 _ _).1 u.1
  refine and_congr ((aux_lem_4089 B₂ u.1).trans ((aux_sym_9551.2.1 _ _).trans ((p₂.2.1 _ _).trans (and_congr (aux_lem_4089 B m1) (aux_lem_4089 B aux_sym_1112))).symm))
    (and_congr (iff_of_true s fun v c w d => Submodule.mem_comap.2 (by rw [mulVecLin_apply, h.aux_sym_1028]; exact s _ c _ d)) ?_)
  rw [h.aux_decl_311 a.l m1 aux_sym_1112, ← eq_of_matrix_lem_420]
  exact comap_iff_of_matrix_lem.symm
theorem aux_eq_lem_8239 (lv : F.aux_sym_3085) (m : p ∈ B.X r) {γ} (u : aux_sym_2832.AuxNs3229 γ) {δ} (v : δ ∈ B.D.aux_sym_5807 3) :
    ∃ γ', aux_sym_2832.AuxNs3229 γ' ∧ ∃ δ' ∈ B₂.D.aux_sym_5807 3, ∀ w ∈ B.X r, aux_sym_4775 e p (aux_sym_192 γ δ w) = aux_sym_192 γ' δ' (aux_sym_4775 e p w) := by
  obtain ⟨γ', i, -, j⟩ := (a.l.fld_172 g r g r).2.1 1 γ (fun _ => one_mulVec _) u
  refine ⟨γ', i, _, (aux_iff_lem_81 aux_sym_9551 lv dvd_rfl _).2 ⟨1, one_mem _, δ, v, rfl⟩, fun w k => Prod.ext ?_ ?_⟩
  · exact ((j _ m.1 _ k.1).trans (congrArg (aux_sym_2836 · _) (aux_sym_2832.aux_sym_324 _))).symm
  · exact ((aux_eq_lem_1239 1 δ p.2 w.2).trans (congrArg (aux_sym_5035 e · (aux_sym_47 δ w.2)) (aux_sym_122.aux_sym_324 p.2))).symm
variable (aux_sym_4960 : ∀ S ∈ 𝔲, S.IsSymm)
include y aux_sym_4960
omit aux_sym_9551 y in
theorem aux_mem_lem_1128 {𝔥} (u : aux_decl_215 (g + g) (aux_sym_8753 𝔲) ≤ 𝔥) (T T' : aux_sym_3628 (g + r)) (h : aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 T T')) :
    ∀ Z ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T, ∀ Z' ∈ aux_sym_2832.aux_sym_179 (aux_decl_215 g 𝔲) T', aux_sym_2832.aux_sym_7570 𝔥 (aux_sym_2836 Z Z') := fun Z c Z' d => h.aux_lem_26489.1 (aux_sym_2832.aux_subset_lem_45 u _
  ((aux_iff_lem_1302 a.l aux_sym_4960 ((aux_iff_lem_1123 _ _).1 h.1).1 ((aux_iff_lem_1123 _ _).1 h.1).2).2 ⟨Z, c, Z', d, rfl⟩))
theorem aux_sym_347 (h : aux_sym_7570 l (aux_sym_4775 e p z)) (u : aux_decl_215 (g + g) (aux_sym_8753 𝔲) ≤ l.1) : ∃ k, aux_sym_5787 k z ∧ aux_decl_215 g 𝔲 ≤ k.1 ∧ aux_sym_179 k z = {w | aux_sym_7570 l (aux_sym_4775 e p w)} := by
  obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
  obtain ⟨G, q⟩ := aux_sym_4175 a aux_sym_9551 p₂ h.2.2.1
  obtain ⟨𝔨, aux_sym_5336, aux_sym_5555, -⟩ := (a.l.fld_172 g r g r).2.2.1 _ _ _ h.1
  obtain ⟨t1, t2, aux_sym_9222⟩ := ((q p z).1 h).2
  obtain ⟨m1, aux_sym_1112⟩ := (p₂.2.1 _ _).1 t1
  have c : ∀ w, w ∈ aux_sym_4713 (G.comap (linearMapDef_122 ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)) ↔ aux_sym_5035 e₂ 0 w ∈ aux_sym_4713 G := fun w =>
    aux_lem_33201.trans (Iff.trans (forall_congr' fun φ => by
      rw [show φ ∘ aux_sym_5035 e₂ 0 w = aux_sym_5035 e₂ 0 (φ ∘ w) from (aux_eq_lem_10637 0 w φ).trans (congrArg (aux_sym_5035 e₂ · _) (funext fun _ => φ.map_zero))]; rfl) aux_lem_33201.symm)
  refine ⟨(𝔨, G.comap (linearMapDef_122 ℚ e₂ ∘ₗ LinearMap.inr ℚ _ _)), ⟨aux_sym_5336, aux_sym_1112, fun v i w j => ?_, fun w j => (c _).2 ?_⟩,
    aux_lem_1206 a.l aux_sym_4960 aux_sym_5336.1 fun T t => aux_sym_5555.ge (aux_mem_lem_1128 a aux_sym_4960 u _ _ h.1 _ (aux_sym_2832.aux_mem_lem_1481 _ (aux_mem_lem_1261 aux_sym_9551 h).1.1) T t), Set.ext fun w => Iff.trans
      (and_congr (aux_sym_5555 ▸ Iff.rfl) (and_congr ((p₂.2.1 _ _).trans (and_iff_right m1)).symm (((c _).trans ?_).trans (and_iff_right t2).symm)))
      (q p w).symm⟩
  · have := t2 (aux_sym_5035 e₂ 0 v) i (aux_sym_5035 e₂ 0 w) j
    rwa [aux_eq_lem_15649 p₂, mulVec_zero] at this
  · have : ad E₂.L ℝ (aux_sym_5035 e₂ _ _) *ᵥ aux_sym_5035 e₂ 0 _ ∈ aux_sym_4713 G := aux_lem_13239 t2 (aux_sym_5035 e₂ _ _) aux_sym_9222 _ ((c _).1 (aux_sym_7515 j))
    rwa [aux_eq_lem_15649 p₂, mulVec_zero] at this
  · rw [show aux_sym_5035 e₂ 0 (B.aux_decl_311 w - B.aux_decl_311 z) = aux_sym_5035 e₂ (B.aux_decl_311 p) (B.aux_decl_311 w) - aux_sym_5035 e₂ (B.aux_decl_311 p) (B.aux_decl_311 z) by rw [aux_eq_lem_2964, sub_self]]
    exact (aux_sym_4713 G).sub_mem_iff_left aux_sym_9222
theorem aux_iff_lem_1820 (aux_sym_8248 : aux_sym_7009) {S} : aux_sym_9788 M 𝔲 p S ↔ ∃ l z, aux_sym_7570 l (aux_sym_4775 e p z) ∧ aux_decl_215 (g + g) (aux_sym_8753 𝔲) ≤ l.1 ∧ S = aux_sym_1032 M {w | aux_sym_7570 l (aux_sym_4775 e p w)} := by
  constructor
  · rintro ⟨E₂, e₂, 𝔥, G, p₂, n, s, rfl⟩
    obtain ⟨_, _, -, _, -, z, t, -⟩ := n
    obtain ⟨-, _, aux_sym_8248⟩ := aux_sym_8248 g r B B B₂ e E₂ e₂ aux_sym_9551 p₂
    obtain ⟨U, -, aux_sym_8248⟩ := aux_sym_8248 G
    refine ⟨(𝔥, U), z, (aux_sym_8248 _ _ _).2 t, aux_lem_1206 a.l (aux_mem_lem_428 aux_sym_4960) t.1.1 fun Y c => ?_, congrArg _ (Set.ext fun w => (aux_sym_8248 _ _ _).symm)⟩
    obtain ⟨Z, b, Z', d, rfl⟩ := (aux_iff_lem_1302 a.l aux_sym_4960 ((aux_iff_lem_1123 _ _).1 t.1.1).1 ((aux_iff_lem_1123 _ _).1 t.1.1).2).1 c
    exact t.1.aux_lem_26489.2 (s _ _ t.1 Z b Z' d)
  · rintro ⟨l, z, h, u, rfl⟩
    obtain ⟨E₂, e₂, p₂⟩ := y.pd B.E B.E
    obtain ⟨G, q⟩ := aux_sym_4175 a aux_sym_9551 p₂ h.2.2.1
    exact ⟨E₂, e₂, l.1, G, p₂, ⟨z, aux_mem_lem_2483 h⟩, aux_mem_lem_1128 a aux_sym_4960 u, congrArg _ (Set.ext (q p))⟩
end AuxNs1671.T
