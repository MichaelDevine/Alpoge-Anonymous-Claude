import Proofs.NumberField.NumberFieldPolyMatrixMem4

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.L aux_sym_6671.aux_sym_2639 aux_sym_6671.E aux_sym_6671.E.AuxNs2752 aux_sym_6671.Top.U Module NumberField
open aux_sym_6671.aux_sym_2902 (aux_sym_9930 auxDef_306)
open aux_sym_6671.LT.A.K (aux_sym_11009 aux_mem_lem_1143 aux_lem_12049 aux_lem_11039 aux_lem_1662 aux_mem_lem_1535)
open W (aux_sym_8415 aux_sym_816 auxDef_194)
open Algebra (adjoin)
section
variable {F : Type} [Field F] [NumberField F] {D₀ D : AuxStruct54} {l : ℕ} [Fact l.Prime] {ι : aux_sym_3340 D₀ D} {ω : F →+* aux_sym_5046 D.n ℚ} {e : aux_sym_5046 D₀.n F}
  {P : aux_sym_9930 D₀.n D.n F} {i : F →+* auxDef_8242 l} {ε T : aux_sym_5046 D.n ℚ_[l]} {T₀ : aux_sym_5046 D₀.n (auxDef_8242 l)} {𝔩 : aux_sym_6650 D₀.n ℚ_[l]} (h : aux_sym_7730 ι ω e P) (t : aux_sym_6738 P i ε)
include h t
theorem aux_sym_7730.aux_sym_5928 (u : IsUnit T) (u' : T ∈ aux_decl_292 D.L ℚ_[l]) (q : ∀ b, aux_sym_8905 P i (T *ᵥ b) = T₀ *ᵥ aux_sym_8905 P i b)
    (k : ∀ v ∈ aux_sym_130 (e.map i) 𝔩, T₀ *ᵥ v ∈ aux_sym_130 (e.map i) 𝔩) (n : ¬ ∀ v, (T₀ - 1) *ᵥ e.map i *ᵥ v ∈ aux_sym_9307 D₀.L (aux_sym_130 (e.map i) 𝔩)) {𝔥}
    (d : 𝔥 = Submodule.span ℚ_[l] {b | ∃ ω ∈ W.auxDef_2239 D, ∃ a ∈ 𝔩, b = ε *ᵥ aux_sym_274 ω *ᵥ aux_sym_7848 ι *ᵥ a}) :
    𝔥.map T.mulVecLin = 𝔥 ∧ ∃ a, T *ᵥ a - a ∉ aux_sym_9307 D.L 𝔥 := by
  have ind : ∀ V : aux_sym_6650 D.n ℚ_[l], (∀ f, ∀ a ∈ 𝔩, ε *ᵥ aux_sym_3042 _ (ω f) *ᵥ aux_sym_3042 _ ι *ᵥ a ∈ V) → 𝔥 ≤ V := fun V p => d.trans_le
    (Submodule.span_le.2 fun _ ⟨X, c, a, m, r⟩ => (h.aux_sym_5619.ge c).elim fun f s => by rw [r, ← s]; exact p f a m)
  have mem : ∀ f, ∀ a ∈ 𝔩, ε *ᵥ aux_sym_3042 _ (ω f) *ᵥ aux_sym_3042 _ ι *ᵥ a ∈ 𝔥 := fun f a m =>
    d.ge (Submodule.subset_span ⟨_, aux_sym_3892.1 (h.aux_sym_1860 f), a, m, rfl⟩)
  have sp : Submodule.span (auxDef_8242 l) (aux_sym_8905 P i '' (𝔥 : Set _)) = aux_sym_130 (e.map i) 𝔩 := le_antisymm (Submodule.span_le.2 (Set.image_subset_iff.2
    (ind (((aux_sym_130 (e.map i) 𝔩).restrictScalars ℚ_[l]).comap (aux_sym_8905 P i)) fun f a m => by
      rw [Submodule.mem_comap, t.aux_sym_35, h.aux_sym_6979, h.aux_decl_151]
      exact (aux_sym_130 (e.map i) 𝔩).smul_mem _ (aux_mem_lem_2184 m)))) (aux_sym_6709 fun a m => Submodule.subset_span ⟨_, mem 1 a m, by
        rw [t.aux_sym_35, h.aux_sym_6979, h.aux_decl_151, map_one, one_smul]⟩)
  refine ⟨Submodule.eq_of_le_of_finrank_eq ?_ (Submodule.equivMapOfInjective _ (mulVec_injective_iff_isUnit.2 u) 𝔥).finrank_eq.symm,
    not_forall.1 fun z => n (h.top (N := (aux_sym_9307 D₀.L (aux_sym_130 (e.map i) 𝔩)).comap (T₀ - 1).mulVecLin) fun b => ?_)⟩
  · rintro _ ⟨b, m, rfl⟩
    have := h.aux_sym_110 (V := 𝔥) (b := T *ᵥ b) t (fun f => ind (𝔥.comap (aux_sym_3042 _ (ω f)).mulVecLin) fun f' a m => by
      rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, aux_eq_lem_2951 D.mem (aux_mem_lem_1184 (h.aux_sym_1860 f)) t.c, ← mulVec_mulVec,
        mulVec_mulVec _ (aux_sym_3042 _ (ω f)), ← eq_of_matrix_lem_643, ← map_mul]
      exact mem _ a m) (by rw [q, sp]; exact k _ (sp.le (Submodule.subset_span ⟨b, m, rfl⟩)))
    rwa [mulVec_mulVec, ← aux_iff_lem_389.1 u' ε t.c, ← mulVec_mulVec, (linear_map_iff_lem_3 t.id).1 (ind _ (fun _ _ _ => LinearMap.mem_range_self ε.mulVecLin _) m)] at this
  · have := h.aux_sym_10648 (i := i) (z b)
    rw [Submodule.mem_comap, mulVecLin_apply, sub_mulVec, one_mulVec]
    rwa [sp, map_sub, q] at this
theorem aux_sym_7730.aux_decl_456 {a b : aux_sym_3583 D.n ℚ_[l]} {h_step_36266 h_step_39739} (u : ε *ᵥ b = b) (m : aux_sym_8905 P i b ∈ h_step_36266 ⊔ ⨆ j > 0, wt D₀.L (aux_sym_8905 P i a) j)
    (p : h_step_36266 ≤ wt D₀.L (aux_sym_8905 P i a) 0) (q : h_step_36266 ≤ aux_sym_9307 D₀.L h_step_39739) : b ∈ wt D.L a 0 ⊓ aux_sym_9307 D.L (LinearMap.range ε.mulVecLin ⊓
      (h_step_39739.restrictScalars ℚ_[l]).comap (aux_sym_8905 P i)) ⊔ ⨆ j > 0, wt D.L a j := by
  obtain ⟨c, c1, n, n1, r⟩ := Submodule.mem_sup.1 m
  obtain ⟨c', c2, n', aux_sym_6544, r'⟩ := Submodule.mem_sup.1 (aux_lem_12049 (wt D.L a 0 ⊔ aux_sym_11009 D.L a (· > 0)) (fun j aux_sym_3336 v z => aux_sym_3336.eq_or_lt.elim
    (fun s => Submodule.mem_sup_left (End.mem_eigenspace_iff.2 (s ▸ z))) fun s => Submodule.mem_sup_right (aux_mem_lem_1143 s z))
    (h.aux_mem_lem_2137 (p := (0 ≤ ·)) t u (r ▸ add_mem (LT.A.K.aux_lem_21308 le_rfl (aux_sym_4381.1 (p c1))) (aux_lem_11039 (p := (· > 0)) (fun _ => le_of_lt) n1))))
  have z : aux_sym_8905 P i c' - c = 0 := aux_eq_zero_lem_667 (sub_mem (aux_sym_4381.2 (by rw [← h.aux_sym_1028, aux_sym_4381.1 c2, map_zero])) (p c1)) (by
    rw [show aux_sym_8905 P i c' - c = n - aux_sym_8905 P i n' by rw [sub_eq_sub_iff_add_eq_add, ← map_add, r', ← r, add_comm]]
    exact sub_mem n1 (h.aux_mem_lem_360 aux_sym_6544))
  refine Submodule.mem_sup.2 ⟨c', ⟨c2, aux_iff_lem_1782.2 fun v w => ⟨(linear_map_iff_lem_3 t.id).2 (by rw [aux_eq_lem_14165 t.c, (linear_map_iff_lem_3 t.id).1 w.1]), ?_⟩⟩, n', aux_sym_6544, r'⟩
  show aux_sym_8905 P i _ ∈ h_step_39739
  rw [h.aux_sym_1028, sub_eq_zero.1 z]
  exact aux_iff_lem_1782.1 (q c1) _ w.2
end

set_option maxHeartbeats 1000000 in
theorem aux_decl_367 (ul : primeCoprimeDef_9) (aux_sym_5684 : numberFieldSubmoduleRingHomDef_2) (h_step_45846 : submoduleFinsetDef_3) (h_step_7362 : auxDef_2099) (aux_sym_7180 : auxDef_12483) (re : AuxNs2552) (aux_sym_4696 : auxDef_9620) (aux_sym_3795 : auxDef_306) (S : aux_sym_10109) : aux_sym_672 S := by
  intro D₀ U₀ y k l _ p v E x w 𝔱 W st ε₀ h_step_11544 a h₀ h_step_36266 pr h_step_11407 I ⟨a0, a1⟩ nz ne aux_sym_7933 n0 hl ⟨x₀, ⟨h_step_2368, xa⟩, aux_sym_8270, h_step_39739, s1, s2, Z₀, aux_sym_7014, aux_sym_619, aux_sym_2634⟩
  classical
  have c := aux_sym_3892.2 pr.2.1
  have kw := aux_lem_7815 st
  have lw := aux_iff_lem_606.1 (aux_lem_8646 aux_sym_3795 st)
  have aux_sym_7481 := of_ring_hom_lem_197 (aux_sym_1197 l) kw.1
  obtain ⟨aux_sym_7635, aux_sym_4725, h_step_16936⟩ := aux_lem_273 aux_sym_7481
  obtain ⟨h_step_42991, -, aux_sym_3354, aux_sym_1771⟩ := st.pt
  obtain ⟨T, T1, aux_sym_1183, aux_sym_6445, aux_sym_3388, T5⟩ := h_step_7362 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2 _ x₀ h_step_2368 hl.tor.1 xa aux_sym_8270
  obtain ⟨h₁, g1, g2, s, aux_sym_8244, aux_sym_10718⟩ := h_step_45846 _ D₀.L _ I ⟨_, D₀.mem⟩ pr.2.2
  have a2 := mem_of_submodule_lem_82 (submodule_mem_of_matrix_lem_2 c aux_sym_1771 kw.1 a1)
  have aux_sym_3262 := mem_of_ring_hom_lem_17 (aux_sym_1197 l) lw
  generalize hW : W.map (aux_sym_1197 l) = aux_sym_4396 at aux_sym_7481 aux_sym_7635 aux_sym_4725 h_step_16936 a2 aux_sym_3262
  generalize aux_sym_4396⁻¹ = aux_sym_2924 at aux_sym_7635 aux_sym_4725 h_step_16936 a2
  have aux_sym_4629 : ∀ M ∈ adjoin (auxDef_8242 l) {ad D₀.L _ a}, aux_sym_2924 * M * aux_sym_4396 ∈ aux_sym_6470 (auxDef_8242 l) 𝔱 := fun M m =>
    Algebra.adjoin_le (Set.singleton_subset_iff.2 (aux_sym_10576.aux_eq_lem_13733 h_step_16936.2 aux_sym_4725 a ▸ a2)) (aux_mem_lem_959 aux_sym_4725 m)
  have aux_sym_1305 : ∀ v, ad D₀.L _ x₀ *ᵥ v = 0 → T *ᵥ v = v := fun v z => aux_sym_3388 v (aux_lem_1662.2 (LT.A.K.aux_lem_21308 trivial z))
  obtain ⟨N, aux_sym_3759, h_step_3003⟩ := isOfFinOrder_iff_pow_eq_one.1 aux_sym_6445
  have aux_sym_10779 : (aux_sym_2924 * T * aux_sym_4396) ^ N = 1 := by rw [AuxNs4262.aux_eq_lem_13971 aux_sym_4725 aux_sym_7635, h_step_3003, mul_one, aux_sym_4725]
  have ta : Lie.AuxNs120 D₀.L (aux_sym_2924 * T * aux_sym_4396) := (submonoidDef_6 D₀.L).mul_mem ((submonoidDef_6 D₀.L).mul_mem h_step_16936 aux_sym_1183) aux_sym_7481
  have aux_sym_4070 : aux_sym_2924 * T * aux_sym_4396 ∈ aux_decl_292 D₀.L (auxDef_8242 l) :=
    mul_mem (mul_mem (aux_mem_lem_1039 aux_sym_3262 aux_sym_7635) (Algebra.adjoin_le (Set.singleton_subset_iff.2 (aux_mem_lem_683 x₀)) T1)) aux_sym_3262
  have aux_sym_6746 : ∀ b ∈ 𝔱, (aux_sym_2924 * T * aux_sym_4396) *ᵥ aux_sym_10744 _ b = aux_sym_10744 _ b := fun b m => by
    have z : ad D₀.L _ (aux_sym_2924 *ᵥ x₀) *ᵥ aux_sym_10744 _ b = 0 := aux_eq_zero_lem_300 D₀.mem (by
      rw [aux_eq_lem_5927, aux_sym_10576.aux_eq_lem_13733 h_step_16936.2 aux_sym_4725, (aux_lem_26343 aux_sym_1771 (aux_sym_4629 _ xa) (mem_of_submodule_lem_82 (Submodule.subset_span ⟨b, m, rfl⟩))).eq, sub_self])
    rw [← mulVec_mulVec, ← mulVec_mulVec, aux_sym_1305, mulVec_mulVec, aux_sym_4725, one_mulVec]
    rw [← one_mulVec x₀, ← aux_sym_7635, ← mulVec_mulVec, ← aux_sym_10576.aux_sym_1028 aux_sym_7481.2, z, mulVec_zero]
  obtain ⟨L, _, _, _, j, hj⟩ := aux_sym_7180 l (Finset.image₂ (fun M (q : _ × _) => M q.1 q.2) ({aux_sym_2924 * T * aux_sym_4396, ε₀} : Finset (aux_sym_5046 _ _)) Finset.univ)
    fun τ _ m => by
      obtain ⟨M, u, q, -, rfl⟩ := Finset.mem_image₂.1 m
      rcases Finset.mem_insert.1 u with rfl | m
      · exact eq_of_ring_hom_complex_lem_49 re aux_sym_3354 aux_sym_1771 (aux_sym_4629 _ (aux_mem_lem_1535 xa T1)) ta (isOfFinOrder_iff_pow_eq_one.2 ⟨N, aux_sym_3759, aux_sym_10779⟩) τ _ _
      · exact Finset.mem_singleton.1 m ▸ eq_of_ring_hom_complex_lem_98 re c pr.1 τ _ _
  obtain ⟨F, _, aux_sym_4565, j', j'', tr, aux_sym_4775, sp, aux_sym_9054, sub⟩ := aux_sym_4696 l L j
    (Finset.image₂ (fun w k => w k) (insert h₀ (insert Z₀ (insert h₁ s))) Finset.univ)
  have aux_sym_1254 : ∀ M ∈ ({aux_sym_2924 * T * aux_sym_4396, ε₀} : Finset (aux_sym_5046 _ _)), ∃ M' : aux_sym_5046 D₀.n F, M'.map j' = M ∧ M'.map j'' = M := fun M m => by
    choose f q using fun a b => hj (Finset.mem_image₂_of_mem m (Finset.mem_univ (a, b)))
    exact ⟨Matrix.of fun a b => IntermediateField.inclusion aux_sym_4565 (f a b), Matrix.ext fun a b => (aux_sym_4775 _).1.trans (q a b),
      Matrix.ext fun a b => (aux_sym_4775 _).2.trans (q a b)⟩
  obtain ⟨aux_sym_410, t1, t2⟩ := aux_sym_1254 _ (Finset.mem_insert_self _ _)
  obtain ⟨e, rfl, e2⟩ := aux_sym_1254 ε₀ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have inj : ∀ {A B : aux_sym_5046 D₀.n F}, A.map j' = B.map j' → A = B := fun q => Matrix.map_injective j'.injective q
  have e0 : e ≠ 0 := fun z => pr.2.2.1.1 (by simp [z])
  obtain ⟨D, ι, ω, P, h⟩ : ∃ D ι ω P, aux_sym_7730 (D := D) ι ω e P := aux_sym_1070 (aux_lem_29400 st.aux_sym_10990.2.1) (aux_sym_3892.2 fun z => inj (by
      rw [Matrix.map_mul, Matrix.map_mul, aux_eq_lem_10227, pr.2.1])) (inj (Matrix.map_mul.trans pr.1)) e0 fun X q => by
    obtain ⟨z, r⟩ := eq_of_linear_map_lem_69 D₀.mem c pr.1 pr.2.2 (aux_sym_10330 j' q)
    rw [aux_eq_lem_2951 D₀.mem c (aux_sym_10330 j' q), ← Matrix.map_mul] at r
    obtain ⟨a, u⟩ := Function.ne_iff.1 e0
    obtain ⟨b, u : e a b ≠ 0⟩ := Function.ne_iff.1 u
    refine ⟨(X * e) a b / e a b, inj (r.trans (Matrix.ext fun a' b' => Eq.trans ?_ (map_mul j' _ _).symm))⟩
    rw [map_div₀, show j' ((X * e) a b) = z * j' (e a b) from congrFun₂ r a b, mul_div_cancel_right₀ _ ((map_ne_zero j').2 u)]
    rfl
  obtain ⟨ε, h_step_22221⟩ := h.aux_lem_30891 j'
  obtain ⟨ε', h_step_26237⟩ := h.aux_lem_30891 j''
  have pl := h.aux_sym_68 aux_sym_5684 h_step_22221 pr.2.2
  obtain ⟨X, aux_sym_10091⟩ := h.aux_sym_10091
  obtain ⟨aux_sym_6249⟩ := nonempty_of_submodule_lem aux_sym_10091 h.aux_sym_4680
  obtain ⟨t, q, aux_sym_1323, aux_sym_1492, aux_sym_4257, aux_sym_9620⟩ : ∃ t, P * aux_sym_3042 F t = aux_sym_410 * P ∧ D.Hom D t ∧ IsOfFinOrder t ∧ t ∈ aux_decl_292 D.L ℚ ∧ ∀ b ∈ 𝔱, t *ᵥ ι *ᵥ b = ι *ᵥ b :=
    h.aux_sym_6437 (inj (by rw [Matrix.map_mul, Matrix.map_mul, t1, aux_iff_lem_389.1 aux_sym_4070 _ c])) (aux_sym_2902.PolyMatrixNs23.aux_lem_29620 j' (t1 ▸ ta.2))
      (isOfFinOrder_iff_pow_eq_one.2 ⟨N, aux_sym_3759, inj (((map_pow j'.mapMatrix aux_sym_410 N).trans ((congrArg (· ^ N) t1).trans aux_sym_10779)).trans
        (map_one j'.mapMatrix).symm)⟩) aux_sym_3354 fun b m => j'.injective.comp_left (show j' ∘ _ = j' ∘ _ by rw [aux_eq_lem_2050, t1, eq_of_ring_hom_lem_31, aux_sym_6746 b m])
  have h_step_1259 := aux_sym_6249.of_prime_lem_125 lw kw
  obtain ⟨aux_sym_5959, -, h_step_53317⟩ := aux_lem_273 h_step_1259.1
  have h_step_48776 : aux_sym_6249.ex _ W * aux_sym_274 t * (aux_sym_6249.ex _ W)⁻¹ ∈ aux_decl_292 D.L ℚ_[l] := mul_mem (mul_mem (aux_sym_6249.aux_mem_lem_2058 lw) (aux_mem_lem_1862 aux_sym_4257)) (aux_mem_lem_1039 (aux_sym_6249.aux_mem_lem_2058 lw) aux_sym_5959)
  have aux_sym_5665 : ∀ i : F →+* auxDef_8242 l, aux_sym_410.map i = aux_sym_2924 * T * aux_sym_4396 → ∀ b, aux_sym_8905 P i ((aux_sym_6249.ex _ W * aux_sym_274 t * (aux_sym_6249.ex _ W)⁻¹) *ᵥ b) = T *ᵥ aux_sym_8905 P i b :=
    fun i r b => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, h.aux_lem_10112 aux_sym_6249 lw, show aux_sym_274 t = aux_sym_3042 _ t from rfl, h.pm, q, Matrix.map_mul, ← mulVec_mulVec, ← aux_eq_lem_4177, r,
        ← mulVec_mulVec, ← hW, ← h.aux_lem_10112 aux_sym_6249 lw, hW, mulVec_mulVec b, aux_sym_5959, one_mulVec, mulVec_mulVec, ← mul_assoc, aux_sym_7635, one_mul]
  have aux_sym_4565 : ∀ w ∈ insert h₀ (insert Z₀ (insert h₁ s)), w ∈ I → ∃ b, ε *ᵥ b = b ∧ aux_sym_8905 P j' b = w := fun w m u =>
    h.lift h_step_22221 (fun k => sp _ (Finset.mem_image₂_of_mem m (Finset.mem_univ k))) ((linear_map_iff_lem_3 pr.1).1 u)
  obtain ⟨h', h1, rfl⟩ := aux_sym_4565 h₀ (by simp) hl.aux_sym_8744.1
  obtain ⟨Z, aux_sym_10725, rfl⟩ := aux_sym_4565 Z₀ (by simp) (s1 aux_sym_7014).1
  refine ⟨D, ι, ε, t, aux_sym_6249.ex _ W, _, LinearMap.range ε.mulVecLin ⊓ (h_step_39739.restrictScalars ℚ_[l]).comap (aux_sym_8905 P j'), h', Z,
    ⟨⟨h.aux_sym_10448, h.aux_sym_10091, pl, h.aux_sym_4680⟩, ⟨aux_sym_1323, aux_sym_1492, aux_iff_lem_606.2 (aux_mem_lem_1862 aux_sym_4257), aux_sym_9620, h_step_1259, aux_iff_lem_606.2 (aux_sym_6249.aux_mem_lem_2058 lw), aux_sym_6249.aux_eq_lem_16650 lw⟩, ⟨⟨ε', h.aux_sym_68 aux_sym_5684 h_step_26237
      (e2 ▸ pr.2.2), ?_, rfl⟩, ?_⟩, h.aux_lem_30719 h_step_22221 h1 hl.aux_sym_8744.2.1, ?_, ⟨⟨Z, aux_sym_10725⟩, aux_sym_7014⟩, fun z => aux_sym_619 (by rw [z, map_zero]), h.aux_sym_209 h_step_22221 aux_sym_10725 aux_sym_2634,
      fun b m => ?_⟩, ?_, fun M m m' α u => ?_⟩
  · rw [aux_eq_lem_2951 D.mem h_step_22221.c h_step_26237.c]
    exact ext_iff_mulVec.2 fun b => (mulVec_mulVec _ _ _).symm.trans (((h_step_26237.ker _).1 (h.aux_sym_8686 h_step_22221 aux_sym_9054 b)).trans (zero_mulVec b).symm)
  · refine h.aux_sym_5928 h_step_26237 ((h_step_1259.1.1.mul (aux_sym_1492.isUnit.map (AuxNs4262.aux_decl_38 ℚ_[l]))).mul h_step_53317.1) h_step_48776 (aux_sym_5665 _ t2) ?_ ?_ rfl <;> rw [e2]
    · exact LT.A.K.aux_sym_472 (aux_mem_lem_1535 xa T1) (aux_iff_lem_1782.1 (n0 a0))
    · refine fun z => ne (aux_eq_lem_12931 c pr.1 pr.2.2 nz (aux_sym_6709 fun _ _ => ⟨_, rfl⟩) fun v => T5 _ aux_lem_19648 (fun v => ?_) ⟨v, rfl⟩)
      have := aux_sym_1305 (v - e.map j' *ᵥ v) (by rw [mulVec_sub, ← aux_eq_lem_12483 c, (linear_map_iff_lem_3 pr.1).1 h_step_2368, sub_self])
      rw [mulVec_sub, sub_eq_sub_iff_sub_eq_sub] at this
      simpa only [this, sub_mulVec, one_mulVec] using z v
  · have f : ∀ b, ε *ᵥ b = b → T *ᵥ aux_sym_8905 P j' b = aux_sym_8905 P j' b → (aux_sym_6249.ex _ W * aux_sym_274 t * (aux_sym_6249.ex _ W)⁻¹) *ᵥ b = b := fun b u r =>
      h_step_22221.inj (by rw [mulVec_mulVec, ← aux_iff_lem_389.1 h_step_48776 _ h_step_22221.c, ← mulVec_mulVec, u]) u ((aux_sym_5665 _ t1 b).trans r)
    rintro b (rfl | m)
    · exact ⟨h1, f _ h1 (aux_sym_1305 _ (LT.A.K.aux_eq_zero_lem_1820 (aux_sym_4381.1 (hl.aux_sym_8744.2.2.1 ((hl.tor.2.1 x₀).1 ⟨h_step_2368, xa⟩).1).2)))⟩
    · exact ⟨(linear_map_iff_lem_3 h_step_22221.id).1 m.1, f _ ((linear_map_iff_lem_3 h_step_22221.id).1 m.1) (aux_sym_3388 _ (s1 m.2).2)⟩
  · refine h.aux_decl_456 h_step_22221 (by rw [mulVec_mulVec, h_step_22221.id]) ?_ (hl.aux_sym_8744.2.2.1.trans inf_le_right) s2
    rw [h_step_22221.aux_sym_35, show aux_sym_7848 ι = aux_sym_3042 _ ι from rfl, h.aux_decl_151]
    exact hl.le.1 (aux_sym_7933 (aux_mem_lem_2184 m))
  · exact h.aux_sym_9828 h_step_22221 g2 (fun w m => aux_sym_4565 w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert.2 m)))
      (m.elim (· ▸ g1) fun m => (aux_sym_8244 w m).1)) (fun a m => (aux_sym_8244 a m).2) aux_sym_10718
  · obtain ⟨g, rfl⟩ := PadicMatrixNs4.mk ⟨m', pl, ul D l M Fact.out m m'⟩ u
    rw [aux_eq_lem_8987]
    exact PadicMatrixNs4.aux_lem_4658 g (h.gen ul h_step_22221 pl sub h_step_42991.1 (st.aux_sym_10990.2.2.1 ▸ st.aux_sym_10990.1.1) m m')
end aux_sym_6671.E7
