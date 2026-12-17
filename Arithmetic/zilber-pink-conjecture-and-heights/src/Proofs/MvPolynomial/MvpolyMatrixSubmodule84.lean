import Proofs.MvPolynomial.MvpolyPolyMatrix198

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.M.AuxNs2740
open aux_sym_6671 aux_sym_6671.aux_sym_4702 aux_sym_6671.aux_sym_4702.aux_sym_6157 aux_sym_6671.AuxNs64 aux_sym_6671.aux_sym_3000 Matrix MvPolynomial AuxNs924
attribute [local irreducible] aux_sym_9569
variable {F : ℕ → ℕ} (g : AuxStruct114 F) {T : aux_sym_6157} {m : T.aux_sym_6412} {R : ℕ}
include g
theorem aux_sym_1588 (fl : cardDef F) (ne : auxDef_4192 F) (h : aux_sym_67 m R) (o : m.auxDef_5809 ⊤) : Ab (F (F (F R))) fun _ V => m.auxDef_5809 V := fun p a b V c i => by
  classical
  have l : R ≤ F R := aux_sym_624 g 0 R
  have aux_sym_8407 : 65536 ≤ F R := le_trans h.1 l
  have aux_sym_1403 : ∀ c, aeval m.z (monomial c (1 : aux_sym_4014)) = m.aux_sym_176 c := fun c => by rw [aeval_monomial, map_one, one_mul]; rfl
  obtain ⟨G, g1, g2⟩ : ∃ G : Finset (MvPolynomial m.κ aux_sym_4014), G.card ≤ F (F R) ∧
      ∀ P, P ∈ G ↔ AuxNs30 (F R) P ∧ (aeval m.z P = 0 ∨ ∃ c ∈ m.χ, monomial c 1 = P) := by
    obtain ⟨f, n⟩ := aux_sym_4970.aux_lem_1816 (σ := m.κ) (aux_sym_4970.aux_lem_8175 (K := aux_sym_4014) (F R)) (F R)
    exact ⟨f.toFinset.filter _, (Finset.card_filter_le _ _).trans ((Set.ncard_eq_toFinset_card _ f).ge.trans (n.trans ((aux_sym_32 ((aux_sym_4970.aux_le_lem_8177 _).trans
      (Nat.le_add_right _ 2)) ((aux_sym_32 (x := F R) (by omega) (h.2.1.trans (by omega))).trans ((aux_sym_2349 2 _).trans (Nat.le_add_right _ 2)))).trans
        ((aux_le_lem_5047 (k := 4) aux_sym_8407).trans (aux_sym_624 g 1 _))))), fun P => Finset.mem_filter.trans (and_congr_left' f.mem_toFinset)⟩
  obtain ⟨N, u, e⟩ := o i
  choose P q using fun c => m.aux_sym_4136 (S := (aeval m.z : _ →ₐ[aux_sym_4014] T.R).range.toSubring) (fun c _ => Subalgebra.algebraMap_mem _ c)
    (fun i => ⟨X i, aeval_X _ i⟩) (u c).2
  replace q : ∀ c, aeval m.z (P c) = u c := q
  obtain ⟨x, hx⟩ := Ideal.mem_span_range_iff_exists_fun.1 (show X i ^ N ∈ Ideal.span (Set.range (Subtype.val : G → _)) by
    rw [← sub_add_cancel (X i ^ N) (∑ c ∈ m.χ, P c * monomial c 1)]
    refine add_mem (((ne T m R h).1.trans_le (Ideal.span_mono (t := .range (Subtype.val : G → _)) fun P k =>
      ⟨⟨P, (g2 P).2 ⟨k.1, .inl k.2⟩⟩, rfl⟩)) (RingHom.mem_ker.2 (by
      simp only [map_sub, map_pow, map_sum, map_mul, aeval_X, q, aux_sym_1403, e, sub_self]))) (sum_mem fun c k => Ideal.mul_mem_left _ _
        (Ideal.subset_span ⟨⟨_, (g2 _).2 ⟨⟨(totalDegree_monomial_le _ _).trans (((m.aux_sym_9719.2 c k).trans_le h.2.2.1).trans l), fun d => ?_⟩,
          .inr ⟨c, k, rfl⟩⟩⟩, rfl⟩))
    rw [coeff_monomial]
    split_ifs
    exacts [by simpa using aux_lem_17504 (K := aux_sym_4014) (R := F R) (c := 1) (abs_le.2 ⟨by omega, by omega⟩) (by omega), aux_sym_738 (by omega)])
  replace hx : ∀ j, ((of fun (_ : Unit) (j : G) => j.1) *ᵥ x) j = X i ^ N := fun _ => (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hx
  obtain ⟨y, aux_sym_2778, y2⟩ := fl m.κ Unit G _ (of fun _ j => j.1) (aux_sym_8407.trans (aux_sym_624 g 0 _)) (h.2.1.trans (l.trans (aux_sym_624 g 0 _)))
    ((Fintype.card_coe G).trans_le g1) (fun _ j => aux_sym_2248 ((g2 _).1 j.2).1 (aux_sym_624 g 0 _)) p a b V c ⊤ le_top x fun j d => ⟨by
      rw [hx, X_pow_eq_monomial, coeff_monomial]; split_ifs; exacts [one_mem _, zero_mem _], trivial⟩
  have : m.z i ^ N ∈ Submodule.span (m.A V ⊤) (m.aux_sym_176 '' m.χ) := by
    rw [← aeval_X (R := aux_sym_4014) m.z i, ← map_pow, ← hx (), ← aux_sym_2778, mulVec, dotProduct, map_sum]
    refine sum_mem fun j _ => ?_
    rw [map_mul, mul_comm]
    refine Submodule.smul_mem _ (⟨aeval m.z (y j), ?_⟩ : m.A V ⊤) (?_ : aeval m.z j.1 ∈ _)
    · rw [aeval_def, eval₂_eq]
      exact sum_mem fun d _ => mul_mem (m.aux_sym_3826 (y2 j d).1) (m.aux_mem_lem_1651 V d)
    obtain k | ⟨c, k, k'⟩ := ((g2 _).1 j.2).2
    · rw [k]; exact zero_mem _
    · rw [← k', aux_sym_1403]; exact Submodule.subset_span ⟨c, k, rfl⟩
  exact ⟨N, ((Submodule.mem_span_image_finset_iff_exists_fun' _).1 this).imp fun _ => Eq.symm⟩
omit g in
theorem of_complex_lem_699 {α β : Type} [AuxNs165 ℂ α] [AuxNs165 ℂ β] {S : β × α → Prop} (h : aux_sym_7604 R S) : aux_sym_7604 R fun w : α × β => S w.swap := fun _ a _ a' e =>
  have k : ∀ (a : α × β) (P : MvPolynomial (AuxNs165.ι ℂ (β × α)) ℂ), aux_sym_4729.ev a (rename Sum.swap P) = aux_sym_4729.ev a.swap P := fun a P =>
    (eval_rename _ _ P).trans (congrArg (eval · P) (funext fun i => by cases i <;> rfl))
  h () a.swap () a'.swap fun P Q p q => by
    rw [← k a P, ← k a Q, ← k a' P, ← k a' Q]
    exact e _ _ (of_mvpoly_lem_49 Sum.swap_leftInverse.injective p) (of_mvpoly_lem_49 Sum.swap_leftInverse.injective q)
theorem aux_sym_7356 (en : complexDef_352 F) (aux_sym_4045 : auxDef_6583 F) (h : aux_sym_67 m R) {m' : T.aux_sym_6412} (h' : aux_sym_67 m' R) {γ : T.G} {ξ : T.X} (j : AuxStruct27 ξ) (s : aux_sym_4881 m R m' γ) :
    aux_sym_4881 m' (F (F (F R))) m γ⁻¹ := fun i => by
  have l : R ≤ F R := aux_sym_624 g 0 R
  have w := K.AuxNs366.aux_lem_6471 (m'.κ → ℂ) (m.κ → ℂ) (F R) (le_trans h.1 l) (aux_sym_4790.trans_le (h'.2.1.trans l)) (aux_sym_4790.trans_le (h.2.1.trans l)) _
    (of_complex_lem_699 (aux_sym_4045 T m R h _ _ h'.2.1 s)) () (aux_sym_6799 m' (γ • ξ)) (aux_sym_6799 m ξ) ⟨ξ, Prod.ext rfl (funext fun i => aux_sym_1812 γ ξ (m'.z i))⟩
  have aux_sym_4494 := Set.Finite.pi' fun i => aux_sym_347 m' (T.ρ γ (m.z i)) (γ • ξ)
  replace w := complex_lem_202 (w.2 (aux_sym_4494.countable.mono (by
    rintro b ⟨x, e⟩ i
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact ⟨γ • x, (funext fun i => (aux_sym_1812 γ x (m'.z i)).symm).trans e, T.aux_sym_2867 γ (m.z i) x⟩))).1 (aux_sym_624 g 2 (F R))
  refine (en T m' _ (aux_lem_8788 h' (l.trans (aux_sym_624 g 0 (F R)))) _).1 (γ • ξ) (fun _ _ e => (T.ρ γ⁻¹).injective (j (by rw [aux_sym_1812, aux_sym_1812]; exact e))) ?_
  rw [aux_sym_1812, inv_smul_smul]
  exact fun _ => w (i, ())
theorem aux_sym_1704 (aux_sym_4919 : aux_sym_6671.aux_sym_7922.auxDef_11956) (r1 : complexDef_498 F) (fl : cardDef F) (ne : auxDef_4192 F) (en : complexDef_352 F) (aux_sym_4045 : auxDef_6583 F) : M.auxDef_11956 (aux_sym_8270 F) := fun T m R h => by
  have x : ∀ j, j ≤ 99 → F^[j] R ≤ aux_sym_8270 F R := fun j h => aux_decl_371 g j h
  refine ⟨fun m' γ h' s => ?_, fun x k p a b V c => aux_iff_lem_218.2 ⟨fun i => ?_, ((m.aux_sym_8060 _).1 ⟨x, rfl⟩).1.imp fun _ => .imp_right fun u i w => ?_⟩,
    fun o => aux_lem_18205 (aux_sym_1588 g fl ne h o) (x 3 (by omega))⟩
  rotate_left
  · exact (AuxNs4118.eq_zero_of_prime_lem_11 (z := aux_sym_6799 m x i) K.AuxNs366.aux_sym_1298 a b c (k (i, ()))).trans_le (by split_ifs <;> simp)
  · exact (map_one _).trans_le ((AuxNs4118.eq_zero_of_prime_lem_11 (z := aux_sym_6799 m x i) K.AuxNs366.aux_sym_1298 a b c (k (i, ()))).trans (if_neg (u i w))).ge
  have l : R ≤ F R := aux_sym_624 g 0 R
  have aux_sym_1247 : R ≤ F (F R) := l.trans (aux_sym_624 g 0 (F R))
  have aux_sym_9616 : F (F (F R)) ≤ aux_sym_8270 F R := x 3 (by omega)
  have aux_sym_9368 : F (F R) ≤ aux_sym_8270 F R := x 2 (by omega)
  have aux_sym_8407 : aux_sym_6058 (F R) := le_trans h.1 l
  have c := aux_sym_4790.trans_le (h.2.1.trans l)
  have c' := aux_sym_4790.trans_le (h'.2.1.trans l)
  obtain ⟨-, ⟨ξ, j⟩, -⟩ := ne T m R h
  have aux_sym_638 : ∀ x, aux_sym_9152 ℂ (F R) (aux_sym_6799 m x) (aux_sym_6799 m' (γ • x)) := fun x i => by
    have := ((en T m R h _).2 (s i.1)).1 x
    rw [aux_sym_1812] at this
    exact this ()
  have s' := aux_sym_7356 g en aux_sym_4045 h h' j s
  refine ⟨fun i => aux_sym_7434 (s' i) aux_sym_9616, fun f k => aux_sym_7434 ((en T m _ (aux_lem_8788 h aux_sym_1247) _).1 ξ j ?_) aux_sym_9616, fun x k i => aux_sym_8505
    (K.AuxNs366.aux_sym_8548.1 _ _ _ aux_sym_8407 c c' (aux_sym_6799 m x) (aux_sym_6799 m' (γ • x)) (fun i => aux_sym_8505 (k i) l) (aux_sym_638 x) i) ((aux_sym_624 g 1 (F R)).trans aux_sym_9368),
    fun p a b V d => ⟨fun f => ⟨fun k => ?_, fun k => ?_⟩, fun x => ?_⟩⟩
  · rw [aux_sym_1812]
    exact r1 _ _ _ aux_sym_8407 c c' _ _ _ (aux_sym_638 ξ) (complex_lem_96 (((en T m' R h' f).2 k).1 (γ • ξ)))
  · rw [← aux_sym_74 γ⁻¹ f, inv_inv]
    exact mem_of_alg_hom_lem_49 (T.ρ γ⁻¹).toAlgHom (fun i => aux_lem_18205 ((en T m R h _).2 (s i)).2.1 (aux_sym_1247.trans aux_sym_9368) p a b V d) k
  · rw [← inv_inv γ]
    exact mem_of_alg_hom_lem_49 (T.ρ γ⁻¹⁻¹).toAlgHom (fun i => aux_lem_18205 ((en T m' _ (aux_lem_8788 h' (aux_sym_1247.trans (aux_sym_624 g 0 (F (F R))))) _).2 (s' i)).2.1 aux_sym_9616 p a b V d) k
  have e : ∀ V x, (m'.aux_sym_3628 V (γ • x) ↔ m.aux_sym_3628 V x) ↔ (aux_sym_8100 m'.χ V (fun i => T.ev x (T.ρ γ⁻¹ (m'.z i))) ↔ aux_sym_8100 m.χ V (aux_sym_6799 m x)) := fun V x => by
    simp only [aux_sym_1812, aux_iff_lem_218]; rfl
  exact (e V x).2 (aux_lem_18205 (aux_sym_8744 g aux_sym_4045 h _ h'.2.1 s (fun V w => aux_sym_8100 m'.χ V w.2 ↔ aux_sym_8100 m.χ V w.1) (fun _ _ _ _ k u =>
    (k.aux_decl_444 _ fun i => .inr (i, ())).symm.trans (u.trans (k.aux_decl_444 _ fun i => .inl (i, ())))) (AuxNs2729.aux_lem_2477 ((aux_sym_4919 T m m').1 γ)
      fun _ V k x => (e V x).1 (k.2 x))) aux_sym_9368 p a b V d x)
end aux_sym_4729.M.AuxNs2740
