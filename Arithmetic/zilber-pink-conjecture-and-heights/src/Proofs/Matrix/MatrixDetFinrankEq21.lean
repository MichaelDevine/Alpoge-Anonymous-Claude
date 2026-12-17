import Proofs.IntermediateField.IntermediateFieldMvpolyPolyLe28
import Proofs.Matrix.MatrixDetFinrankNonempty

set_option autoImplicit false
set_option linter.all false
set_option maxSynthPendingDepth 3
noncomputable section
namespace aux_sym_4729.aux_sym_5021
open aux_sym_6671 Matrix Module Complex aux_sym_6671.L aux_sym_6671.Top.U
open aux_sym_6671.Lie (AuxNs2409 aux_sym_3590 AuxNs79 aux_sym_833 aux_sym_5425 aux_sym_8163 matrixDef_312 aux_sym_1028)
open aux_sym_6671.Top (aux_sym_6424 aux_sym_10258 AuxStruct28 AuxNs781)
variable {F G : Sc} {R r : ℕ} {D : AuxStruct54} {E E' : aux_sym_6424} {A : aux_sym_3535 r}

theorem eq_of_finrank_lem_5 (mv : Lie.auxDef_899) {n} {L : MatrixSumStruct n} {J} (P : AuxNs2409 L J E A ⊤) (j : J ∈ aux_sym_8060 L) (aux_sym_8320 : aux_sym_3590 E') (cm : aux_sym_3590 E) (le : E' ≤ E)
    (hk : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) (F : P.aux_sym_142) (h : ∀ σ σ' : aux_sym_5908, (∀ a ∈ E', σ a = σ' a) → P.μ σ = P.μ σ') :
    ∃ (J' : _) (P' : AuxNs2409 L J' E A ⊤), ∀ σ, aux_sym_5425 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, aux_sym_5425 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨f, hf⟩ : ∃ f : Fin (3 ^ r) → Fin r → ℤ, Set.Icc (-1) 1 ⊆ Set.range f :=
    ⟨fun i j => (finFunctionFinEquiv.symm i j).1 - 1, fun ν a => ⟨finFunctionFinEquiv fun j => ⟨(ν j + 1).toNat, by
      have : ν j ≤ 1 := a.2 j
      omega⟩, funext fun j => by
        have : -1 ≤ ν j := a.1 j
        simp only [Equiv.symm_apply_apply]; omega⟩⟩
  have := cm.1
  obtain ⟨t, t1, t2⟩ := aux_sym_7594 (fun L c => (aux_sym_9078.F.aux_lem_3728 L c).1) le hk f
  obtain ⟨a, ha, a1⟩ := aux_sym_8320.2.1
  have a0 : ∀ σ : ℂ ≃+* ℂ, (σ a).im ≠ 0 := fun σ e => a1 (conj_eq_iff_im.1
    (σ.injective ((aux_sym_8320.2.2 σ a ha).2.trans (conj_eq_iff_im.2 e))))
  obtain ⟨J', b, P', F', e⟩ := aux_sym_3119 mv P j cm F (le ha) a0 t t1
  have p : ∀ (σ : ℂ ≃+* ℂ) ν, 0 < (σ a).im → aux_sym_5425 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := fun σ ν s w => by
    obtain ⟨J₁, b₁, P₁, -, e₁⟩ := aux_sym_3119 mv P j cm F (le ha) a0 (fun _ => ν) fun _ _ _ => rfl
    obtain ⟨i, rfl⟩ := hf ((e₁ σ).2 s w ▸ box P₁ (connectedComponentIn_subset _ _ b₁) σ)
    obtain ⟨σ', x, y⟩ := t2 σ i
    exact ⟨σ', ((e σ').2 (by rwa [x a ha]) (by rwa [h σ' σ x, y])).trans y⟩
  refine ⟨J', P', fun σ => ⟨(e σ).1, fun ν w => ?_⟩⟩
  rcases lt_or_gt_of_ne (a0 σ) with s | s
  · obtain ⟨σ', x⟩ := p (σ.trans starRingAut) (-ν) (neg_pos.2 s) (by
      rw [aux_sym_4373.conj P σ _ fun _ _ => rfl]; exact aux_lem_16493 w)
    exact ⟨σ'.trans starRingAut, by rw [aux_sym_4373.conj P' σ' _ fun _ _ => rfl, x, neg_neg]⟩
  · exact p σ ν s w
theorem aux_lem_24517 (s : aux_sym_2788 D R) {J} (x : J ∈ aux_sym_8060 D.L) (v : aux_sym_8288 R J) : aux_sym_2788 ⟨_, D.L, J, x⟩ R := aux_iff_lem_965.2 ⟨(aux_iff_lem_965.1 s).1, v⟩
theorem aux_lem_2596 (s : W.auxDef_194 D) : Lie.AuxNs46 D.L := ⟨Nat.pos_of_ne_zero fun e => s.1 (funext fun i => (Fin.cast e i).elim0), s.2⟩
theorem sym (aux_sym_10417 : matrixDef_312) {n} {L : MatrixSumStruct n} {J} (P : AuxNs2409 L J E A ⊤) (y : ∀ σ, Lie.auxDef_4564 A (P.μ σ)) {σ} (z : P.μ σ ≠ 0)
    (aux_sym_2268 : ¬ Lie.Ab A (Set.range P.μ)) : Aᵀ = A ∧ 2 ≤ r := by
  rcases (aux_sym_10417 r A (Set.range P.μ) P.aux_sym_1814.1 (Set.forall_mem_range.2 y) ⟨_, ⟨σ, rfl⟩, z⟩).resolve_left aux_sym_2268 with h | h | h
  · exact (eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 6)).imp_right fun _ => by omega
  · exact (eq_of_matrix_lem_81 h (CartanMatrix.E_isSymm 7)).imp_right fun _ => by omega
  · exact ⟨(eq_of_matrix_lem_81 h.2 (CartanMatrix.D_isSymm r)).1, by omega⟩
section
variable (g : AuxStruct114 F)
include g
theorem aux_sym_1509 (hc : aux_sym_8163) (m0 : Lie.auxDef_899) (ext : auxDef_10730 F) (mv : auxDef_899 F) (P : AuxNs2409 D.L D.y₀ E' A ⊤) (s : aux_sym_2788 D R) (p : aux_sym_5458 R P) (f : AuxNs367 R E)
    (aux_sym_8320 : aux_sym_3590 E') (cm : aux_sym_3590 E) (le : E' ≤ E) (h : 3 ^ r * finrank ℚ E' ≤ finrank ℚ E) :
    ∃ (D' : AuxStruct54) (φ : Matrix (Fin D'.n) (Fin D.n) ℤ), AuxNs79 D'.L D.L φ ∧ aux_sym_10258 D D' (φ.map (Int.cast : ℤ → ℚ)) 0 ∧
      AuxNs781 D' (LinearMap.range (φ.map (Int.cast : ℤ → ℚ)).mulVecLin) ∧ aux_sym_2788 D' (F (F R)) ∧ AuxNs4330 (F (F R)) (φ.map (Int.cast : ℤ → ℚ)) ∧
      ∃ P' : AuxNs2409 D'.L D'.y₀ E A ⊤, P'.aux_sym_142 ∧ aux_sym_5458 (F (F R)) P' ∧ ∀ σ, aux_sym_5425 A (P.μ σ) (P'.μ σ) ∧ ∀ ν, aux_sym_5425 A (P.μ σ) ν → ∃ σ', P'.μ σ' = ν := by
  obtain ⟨D₁, φ, s1, s2, a, b, c, Q, u, e, q⟩ := ext D E' r A P R s aux_sym_8320 p E cm le f
  obtain ⟨J₀, P₀, y⟩ := eq_of_finrank_lem_5 m0 Q D₁.mem aux_sym_8320 cm le h u fun σ σ' h => e ▸ neg_inj.1
    ((aux_sym_4373.conj P σ (σ.trans starRingAut) fun _ _ => rfl).symm.trans (aux_sym_4373.conj P σ' _ fun a b => congrArg star (h a b)))
  obtain ⟨J', x, P', v1, v2, v3, aux_sym_5719⟩ := mv D₁ E r A Q _ s1 cm q u P₀.μ (fun σ => (y σ).1) (aux_sym_4373.conj P₀)
  rw [e, ← v2] at y
  rw [aux_eq_lem_2568] at b
  refine ⟨⟨_, D₁.L, J', connectedComponentIn_subset _ _ x⟩, φ, a, of_matrix_lem_348 hc (of_matrix_lem_74 a) (matrix_injective_lem_2 a.1)
    (mem_connectedComponentIn D.mem) (b ▸ D₁.mem) (b ▸ x), ⟨linear_map_lem_5 (of_matrix_lem_74 a), c.trans (Submodule.span_mono ?_)⟩,
    aux_lem_24517 (aux_lem_32202 (aux_sym_4613 g _) s1) _ aux_sym_5719, (s2.map (Int.castRingHom ℚ)).mono (aux_sym_4613 g _), P', v1, v3, y⟩
  rintro _ ⟨ω, s, v, rfl⟩
  exact ⟨ω, s, _, ⟨v, rfl⟩, rfl⟩
theorem eq_of_matrix_lem_23 (aux_sym_10405 : auxDef_3916 F) {m : ℕ} {B H : Fin m → AuxStruct54} {ρ : ∀ j, Matrix (Fin (B j).n) (Fin D.n) ℚ} {α : ∀ j, Matrix (Fin (H j).n) (Fin (B j).n) ℚ}
    (b : aux_sym_6058 R) (l : m ≤ R) (h : ∀ j, D.Hom (B j) (ρ j)) (k : ∀ x, (∀ j, ρ j *ᵥ x = 0) → ∀ y ∈ D.X, ad D.L ℝ y *ᵥ aux_sym_8218 x = 0)
    (a : ∀ j, aux_sym_10258 (B j) (H j) (α j) 0) (s : ∀ j, aux_sym_2788 (H j) R ∧ (B j).n ≤ R ∧ AuxNs4330 R (α j) ∧ AuxNs4330 R (ρ j)) : ∃ D' ι π γ, aux_sym_9779 D' H ι π ∧
      aux_sym_2788 D' (F^[3] R) ∧ (∀ j, AuxNs4330 (F^[3] R) (π j) ∧ π j * γ = α j * ρ j) ∧ aux_sym_10258 D D' γ 0 ∧ AuxNs4330 (F^[3] R) γ := by
  obtain ⟨D', ι, π, d, s1, s2⟩ := aux_sym_10405 R m H b l fun j => (s j).1
  obtain ⟨γ, e, u⟩ := d.aux_sym_229 h k a
  simp only [mulVec_zero, Finset.sum_const_zero] at u
  refine ⟨D', ι, π, γ, d, aux_lem_32202 (up g R 1 3) s1, fun j => ⟨aux_sym_10453.mono (up g R 1 3) (s2 j).2, e j⟩, u, ?_⟩
  rw [← Matrix.one_mul γ, ← d.sum, Matrix.sum_mul]
  refine sum_mem_of_matrix_finset_lem g (aux_sym_3013 g b 2) (((Finset.card_fin m).trans_le l).trans (up g R 0 2)) fun j _ => ?_
  rw [Matrix.mul_assoc, e]
  exact aux_lem_2140 g (aux_sym_8675 g b) (((Fintype.card_fin _).trans_le (s j).1.2.1.1).trans (aux_sym_4613 g R)) (s2 j).1
    (aux_lem_2140 g b ((Fintype.card_fin _).trans_le (s j).2.1) (s j).2.2.1 (s j).2.2.2)
end

theorem aux_sym_4837 (h : aux_sym_10637 F G) (hc : aux_sym_8163) (aux_sym_10417 : matrixDef_312) (m0 : Lie.auxDef_899) (pj : aux_sym_8800 F) (aux_sym_10991 : auxDef_3777 F) (aux_sym_6069 : auxDef_10986 F) (mv : auxDef_899 F) (ext : auxDef_10730 F) (aux_sym_6786 : auxDef_6186 F)
    (dec : matrixSumDef_7 F) (aux_sym_10405 : auxDef_3916 F) (aux_sym_7269 : auxDef_10264 F) : auxDef_407 G := fun D R s => by
  classical
  have g := h.1
  have b := aux_sym_3013 g s.1
  obtain ⟨m, aux_sym_2765, H, π, ι₀, a, -, k⟩ := dec D R s
  replace aux_sym_2765 := fun j => (aux_sym_2765.trans s.2.1.1).trans (up g R 0 j)
  have one : ∀ j, ∃ (B : AuxStruct54) (α : _) (E : _) (r : ℕ) (A : aux_sym_3535 r) (Q : AuxNs2409 B.L B.y₀ E A ⊤), aux_sym_10258 (H j) B α 0 ∧ aux_sym_3590 E ∧
      (Aᵀ = A ∧ 2 ≤ r ∧ ∃ σ, Q.μ σ ≠ 0) ∧ aux_sym_2788 B (F^[4] R) ∧ AuxNs4330 (F^[4] R) α ∧ aux_sym_5458 (F^[4] R) Q := fun j => by
    obtain ⟨J, x, E, r, A, cm, P, y, p, v⟩ := aux_sym_6069 _ _ (a j).1 (aux_lem_2596 (a j).2.1)
    have x' := connectedComponentIn_subset _ _ x
    have aux_sym_9461 : J ≠ 0 := fun z => (a j).2.1.1 (aux_eq_zero_lem_225 (D := ⟨_, _, J, x'⟩) hc z
      ((connectedComponentIn_eq x).le (mem_connectedComponentIn (H j).mem)))
    obtain ⟨σ, z⟩ := aux_ne_zero_lem_798 P x' aux_sym_9461
    have e : aux_sym_4062 1 *ᵥ J = J := by simp [aux_sym_4062]
    have l : aux_sym_10258 (H j) ⟨_, _, J, x'⟩ 1 0 := of_matrix_lem_348 hc (fun x => by simp) (fun _ _ e => by simpa using e) x (e.symm ▸ x')
      (e.symm ▸ mem_connectedComponentIn x')
    have s1 := aux_lem_24517 (aux_lem_32202 (up g R 1 2) (a j).1) x' v
    by_cases c : Lie.Ab A (Set.range P.μ)
    · obtain ⟨B, α, c1, c2, aux_sym_10146, r', aux_sym_10046, P', -, aux_sym_4544, aux_sym_6327⟩ := aux_sym_6786 ⟨_, _, J, x'⟩ E r A P _ s1 cm p aux_sym_9461 c
      exact ⟨B, α, E, r', _, P', by simpa using aux_lem_29586 l c1, cm, ⟨CartanMatrix.A_isSymm r', aux_sym_10046, aux_sym_4544⟩, aux_lem_32202 (up g R 3 4) aux_sym_10146, aux_sym_10453.mono (up g R 3 4) c2,
        aux_sym_6327.mono (up g R 3 4)⟩
    · exact ⟨⟨_, _, J, x'⟩, 1, E, r, A, P, l, cm, ⟨(sym aux_sym_10417 P y z c).1, (sym aux_sym_10417 P y z c).2, σ, z⟩, aux_lem_32202 (up g R 2 4) s1, fun i k => by
        rw [one_apply]; split_ifs; exacts [aux_lem_14744 (b 4), AuxNs924.aux_sym_738 (aux_sym_6691 (b 4))], p.mono (up g R 2 4)⟩
  choose B α E' r A Q l aux_sym_8320 t s1 s2 aux_sym_7098 using one
  obtain ⟨G₀, ι, ρ, γ, d, d1, d2, d3, aux_sym_5663⟩ := eq_of_matrix_lem_23 g aux_sym_10405 (b 4) (aux_sym_2765 4) (fun j => (a j).2.2.2.2.1) k l fun j =>
    ⟨s1 j, (a j).1.2.1.1.trans (up g R 1 4), s2 j, aux_sym_10453.mono (up g R 1 4) (a j).2.2.1⟩
  obtain ⟨p, pl, E, r1, r2, cm, f, sp, e⟩ := aux_sym_7269 (F^[7] R) (Finset.univ.image E') _ (b 7) le_rfl fun E h => by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 h
    exact ⟨aux_sym_8320 j, (aux_sym_7098 j).1.mono (up g R 4 7)⟩
  choose H' φ _ aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620 P' aux_sym_4065 _ aux_sym_3922 using fun j =>
    have t := e _ (Finset.mem_image_of_mem E' (Finset.mem_univ j))
    aux_sym_1509 g hc m0 ext mv (Q j) (aux_lem_32202 (up g R 4 8) (s1 j)) ((aux_sym_7098 j).mono (up g R 4 8)) f (aux_sym_8320 j) cm t.1 (le_trans (Nat.mul_le_mul_right _
      ((aux_le_lem_439 g (b 4) ((pj _ _ _ _ _ _ _ _ (aux_iff_lem_965.1 (s1 j)).1 (mem_connectedComponentIn (B j).mem) (aux_sym_8320 j) (aux_sym_7098 j)).1.trans (s1 j).2.1.1)).trans
        (up g R 5 7))) t.2)
  obtain ⟨D', ι', ρ', β, c, c1, c2, aux_sym_10146, aux_sym_10046⟩ := eq_of_matrix_lem_23 g aux_sym_10405 (b 10) (aux_sym_2765 10) (fun j => (d.aux_sym_10448 j).hom (d.aux_sym_3129 j)) (fun x h y _ => by
    rw [eq_of_sum_lem_25 d.sum (x := x) (y := 0) fun j => (h j).trans (mulVec_zero _).symm,
      show aux_sym_8218 (0 : aux_sym_3583 G₀.n ℚ) = 0 from funext fun _ => Rat.cast_zero, mulVec_zero]) aux_sym_1323 fun j =>
    ⟨aux_sym_4257 j, (s1 j).2.1.1.trans (up g R 4 10), aux_sym_9620 j, aux_sym_10453.mono (up g R 7 10) (d2 j).1⟩
  obtain ⟨q, w⟩ := c.pre cm fun j => by
    obtain ⟨t1, t2, σ, aux_sym_9222⟩ := t j
    obtain ⟨σ', aux_sym_8421⟩ := (aux_sym_3922 j σ).2 _ aux_lem_1788
    exact ⟨auxDef_14120 (P' j) cm ⟨aux_sym_4065 j, t1, t2, σ', by rwa [aux_sym_8421]⟩, fun _ σ ν w => (aux_sym_3922 j σ).2 ν (aux_lem_14815 (aux_sym_3922 j σ).1 w)⟩
  refine ⟨D', _, 0, _, by simpa using aux_lem_29586 d3 aux_sym_10146, AuxNs3660.mono (h.aux_sym_333 R 14) ⟨(linear_map_of_matrix_lem aux_sym_10046).mono (up g R 13 14), c.aux_sym_198 (linear_map_lem_5 aux_sym_10146.lie) aux_sym_1492 ?_, E,
    D'.n.eq_zero_or_pos.elim (fun z => ⟨aux_lem_32202 (up g R 13 14) c1, f.mono (up g R 8 14), q, w, fun j => (((q.P j).mem ⟨0, (q.P j).aux_sym_1814.2⟩).1
      (funext fun i => (Fin.cast z i).elim0)).elim⟩) ((aux_sym_10991 D' _ c1 ⟨E, q, w⟩).2.2.2 E q w), p, pl.trans (up g R 8 14), r1, r2,
      fun ν n1 aux_sym_6544 f f1 f2 => sp ν n1 aux_sym_6544 f f1 (f2.trans ((β.mulVecLin.finrank_range_le.trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    aux_sym_10453.mono (h.aux_sym_333 R 14) (aux_lem_2140 g (b 13) (((Fintype.card_fin _).trans_le d1.2.1.1).trans (up g R 7 13)) aux_sym_10046 (aux_sym_10453.mono (up g R 7 13) aux_sym_5663)),
    fun _ => AuxNs924.aux_sym_738 ((aux_sym_6691 s.1).trans (h.aux_sym_333 R 0)), fun y _ => ?_⟩
  · rintro j _ ⟨x, rfl⟩
    exact ⟨_, ⟨ι j *ᵥ x, rfl⟩, by rw [mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, (c2 j).2, ← mulVec_mulVec, (d.aux_sym_10448 j).aux_decl_151]⟩
  · rw [add_zero, aux_eq_lem_15563, ← mulVec_mulVec, LinearMap.range_eq_map, aux_lem_7492]
    exact ⟨_, aux_lem_29828, rfl⟩

theorem aux_lem_32686 (h : aux_sym_10637 F G) (l1 : aux_sym_9078.AuxNs382) (on : aux_sym_2281.auxDef_3747) (hc : aux_sym_8163) (c0 : Lie.auxDef_10081) (aux_sym_10417 : matrixDef_312) (m0 : Lie.auxDef_899) (pj : aux_sym_8800 F) (aux_sym_6069 : auxDef_10986 F)
    (aux_sym_5928 : auxDef_10081 F) (mv : auxDef_899 F) (ext : auxDef_10730 F) (aux_sym_7269 : auxDef_10264 F) (aux_sym_4565 : auxDef_5371 F) : auxDef_479 G := by
  have g := h.1
  refine ⟨fun D R d s aux_sym_6833 => ?_, fun D R d s ⟨_, _, ⟨c⟩⟩ => ?_⟩ <;> obtain ⟨J, x, E', r, A, aux_sym_8320, P, y, p, v⟩ := aux_sym_6069 D R d (aux_lem_2596 s) <;>
    have x' := connectedComponentIn_subset _ _ x <;> have aux_sym_4502 : D.X = aux_sym_94 D.L J := connectedComponentIn_eq x <;>
    have d1 := aux_lem_24517 (aux_lem_32202 (aux_sym_4613 g R) d) x' v
  swap
  · obtain ⟨k, aux_sym_5336, m, m1, c', c1, c2, aux_sym_10146⟩ := aux_sym_5928 ⟨_, _, J, x'⟩ E' r A P _ d1 aux_sym_8320 p ((c0 _ _ _ x' _ _ _ P aux_sym_8320).2 ⟨_, _, aux_nonempty_lem_68 l1 on c x⟩)
    obtain ⟨τ, a, b⟩ := on k _ m _ J c' x' _ (aux_sym_4502.le (mem_connectedComponentIn D.mem))
    have l := h.aux_sym_333 R 2
    exact ⟨k, aux_sym_5336.trans l, m, m1.trans l, { c' with τ₀ := τ, mem := a.1, aux_sym_822 := (((l1 k).1 τ a.1).2.2.2.2 _).2 b.symm },
      fun i => aux_sym_10453.mono l (c1 i), fun i => aux_sym_10453.mono l (c2 i), aux_sym_10146.mono l⟩
  have b := aux_sym_3013 g d.1
  obtain ⟨aux_sym_9461, aux_sym_2268⟩ := not_or.1 fun h => aux_sym_6833 (let ⟨g, m, ⟨c⟩⟩ := (c0 _ _ _ x' _ _ _ P aux_sym_8320).1 h
    ⟨g, m, aux_nonempty_lem_68 l1 on c (aux_sym_4502.le (mem_connectedComponentIn D.mem))⟩)
  obtain ⟨σ, z⟩ := aux_ne_zero_lem_798 P x' aux_sym_9461
  have t := sym aux_sym_10417 P y z aux_sym_2268
  obtain ⟨q, ql, E, p1, p2, cm, aux_sym_9634, sp, e⟩ := aux_sym_7269 (F R) {E'} _ (b 1) le_rfl (by simpa using ⟨aux_sym_8320, p.1⟩)
  obtain ⟨le, e⟩ := e E' (Finset.mem_singleton_self _)
  have := aux_sym_8320.1
  have aux_sym_1305 : 0 < finrank ℚ E' := finrank_pos
  obtain ⟨D', φ, a, l, f, s1, s2, P', aux_sym_4002, aux_sym_7098, w⟩ := aux_sym_1509 g hc m0 ext mv (D := ⟨_, _, J, x'⟩) P (aux_lem_32202 (up g R 1 2) d1) (p.mono (up g R 1 2)) aux_sym_9634 aux_sym_8320 cm le
    (le_trans (Nat.mul_le_mul_right _ (aux_le_lem_439 g d.1 ((pj D _ _ _ _ _ _ P (aux_iff_lem_965.1 d1).1 x aux_sym_8320 p).1.trans d.2.1.1))) e)
  obtain ⟨σ', o⟩ := (w σ).2 _ aux_lem_1788
  have i := matrix_injective_lem_2 a.1
  obtain ⟨y', t', m, ϱ, ψ, a', z', e', dt, -⟩ := aux_sym_4565 D' _ ⟨fun h => z (funext fun i => by
      have := P'.aux_sym_4448 σ' i
      rw [show aux_sym_135 D'.y₀ = 0 from funext fun k => Complex.ofReal_eq_zero.2 (congrFun h k), aux_sym_1028, aux_eq_zero_lem_1359, zero_mulVec, o] at this
      simpa using (smul_eq_zero.1 this.symm).resolve_right (aux_sym_4373.aux_sym_82 P' σ' i)), (aux_lem_20427 P' D'.mem).2⟩
    (ne_of_finrank_lem P' D'.mem cm aux_sym_4002 (((aux_sym_6691 (b 1)).trans (Nat.le_mul_of_pos_right _ aux_sym_1305)).trans e))
    ⟨s1, _, mem_connectedComponentIn D'.mem, E, r, A, P', cm, aux_sym_4002, t.1, t.2, aux_sym_7098⟩
  refine ⟨D', _, (aux_sym_9261 D'.L ℤ).det.natAbs, le_trans (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (aux_le_lem_3384 (det_lem_22 g (b 7)
      (((Fintype.card_fin _).trans_le s1.2.1.1).trans (up g R 4 7)) (aux_lem_4616 g (aux_iff_lem_965.1 s1).1))))) (h.aux_sym_333 R 8),
    AuxNs3660.mono (h.aux_sym_333 R 4) ⟨linear_map_of_matrix_lem s2, f, E, ⟨s1, aux_sym_7098.1, auxDef_14120 P' cm ⟨aux_sym_4002, t.1, t.2, σ', o ▸ z⟩, fun _ σ ν v => (w σ).2 ν (aux_lem_14815 (w σ).1 v),
      fun _ => aux_sym_7098⟩, q, ql.trans (up g R 2 4), p1, p2, fun ν n1 aux_sym_6544 g g1 g2 => sp ν n1 aux_sym_6544 g g1 (g2.trans
        (((LinearMap.finrank_range_le _).trans_eq (finrank_fin_fun ℚ)).trans d1.2.1.1))⟩,
    ⟨y', t', m, ϱ, ψ, a', z', e', dt.mono (h.aux_sym_333 R 5)⟩, ⟨⟨1, one_pos, le_rfl, fun i j => by simp⟩,
      (LinearMap.finrank_range_of_inj i).trans (finrank_fin_fun ℚ), l.lie,
      fun y h => (congrArg (· ∈ D'.X) (add_zero _)).mp (l.mem y (aux_sym_4502.le h)), by simp, f.2.trans (Submodule.span_mono ?_)⟩, aux_sym_10453.mono (h.aux_sym_333 R 4) s2⟩
  rintro _ ⟨ω, c, _, ⟨v, rfl⟩, rfl⟩
  exact ⟨ω, v, c, rfl⟩
end aux_sym_4729.aux_sym_5021
