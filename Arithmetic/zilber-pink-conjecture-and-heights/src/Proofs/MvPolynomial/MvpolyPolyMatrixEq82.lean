import Proofs.Matrix.MatrixComplexFinset19

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5183
open Matrix Finset
variable {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} {ϖ u v m : aux_sym_8101 r} {s : Finset (aux_sym_8101 r)} {col I : Finset (Fin r)} {i : Fin r}
variable {n : ℕ} {g : Fin n → Fin r} (w : aux_sym_10804 A ϖ s col) (c : A.submatrix g g = CartanMatrix.A n)
include w c
theorem submodule_complex_eq_of_matrix_lem_2 {η : Fin r → ℂ} (aux_sym_5940 : ∀ i, η i ≠ 0) (m₀ : aux_sym_8101 r) (x : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) (d : x.det = 1) :
    (∀ m ∈ s, aux_sym_78 A ϖ g m = {0} → AuxNs30 A ϖ s g x * aux_sym_1872 s g m = aux_sym_1872 s g m * x) ∧
    (∀ C, aux_sym_1951 (aux_decl_370 A ϖ s col (univ.image g)) C → C * AuxNs30 A ϖ s g x = AuxNs30 A ϖ s g x * C) ∧
    (∀ W : Submodule ℂ (aux_sym_9930 s), (∀ X ∈ aux_decl_370 A ϖ s col (univ.image g), AuxStruct23 X W) → ∃ G', G' * AuxNs30 A ϖ s g x = 1 ∧ AuxStruct196 W (AuxNs30 A ϖ s g x) G') ∧
    ∀ y, yᵀ * (diagonal fun k => ∏ i, η i ^ (m₀ + aux_sym_6987 g k) i) * x = (diagonal fun k => ∏ i, η i ^ (m₀ + aux_sym_6987 g k) i) →
      (AuxNs30 A ϖ s g y)ᵀ * (diagonal fun p : s => ∏ i, η i ^ p.1 i) * AuxNs30 A ϖ s g x = diagonal fun p : s => ∏ i, η i ^ p.1 i := by
  have ad : ∀ u v : aux_sym_8101 r, ∏ i, η i ^ (u + v) i = (∏ i, η i ^ u i) * ∏ i, η i ^ v i := fun u v => by
    simp only [Pi.add_apply, zpow_add₀ (aux_sym_5940 _), prod_mul_distrib]
  have nz : ∀ u : aux_sym_8101 r, ∏ i, η i ^ u i ≠ 0 := fun u => prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (aux_sym_5940 i)
  revert x
  refine of_matrix_det_lem_38 ?_ fun a b t x aux_sym_1303 ⟨aux_sym_7635, aux_sym_4725, aux_sym_5959, aux_sym_6145⟩ => ?_
  · rw [matrix_complex_eq_lem_54 w c]
    refine ⟨by simp, by simp, fun W _ => ⟨1, by simp [AuxStruct196]⟩, fun y e => ?_⟩
    rw [transpose_eq_one.1 ((isUnit_diagonal.2 (Pi.isUnit_iff.2 fun k => (nz _).isUnit)).mul_right_cancel
      ((mul_one _).symm.trans (e.trans (one_mul _).symm))), matrix_complex_eq_lem_54 w c]
    simp
  have ne : a ≠ b := by rintro rfl; simp [AuxStruct17] at aux_sym_1303
  obtain ⟨n1, aux_sym_6544⟩ := aux_eq_zero_lem_1955 (g := g) w aux_sym_1303
  rw [eq_of_matrix_complex_lem_125 w c aux_sym_1303]
  refine ⟨fun m u e => ?_, fun C k => Commute.mul_right (aux_sym_4725 C k) ((Commute.one_right C).add_right (Commute.smul_right (k _ n1) t)),
    fun W k => ?_, fun y e => ?_⟩
  · rw [Matrix.mul_assoc, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, aux_sym_4453 w c u e ne, ← Matrix.mul_assoc, ← aux_sym_7635 m u e,
      Matrix.mul_assoc, transvection, Matrix.mul_add _ 1, Matrix.mul_one, ← Matrix.mul_smul, smul_single, smul_eq_mul, mul_one]
  · obtain ⟨G', g1, g2⟩ := aux_sym_5959 W k
    refine ⟨_, ?_, g2.mul (aux_sym_4519 (k _ n1) aux_sym_6544 t)⟩
    rw [mul_assoc, ← mul_assoc G', g1, one_mul]
    simp [add_mul, mul_add, aux_sym_6544]
  have k := eq_of_complex_lem_952 (s := s) (g := g) (a := a) (b := b) (d := fun p => ∏ i, η i ^ p.1 i)
    (d' := (∏ i, η i ^ (aux_sym_6987 g b - aux_sym_6987 g a) i) • fun p => ∏ i, η i ^ p.1 i) fun p q e => by rw [e, ad, mul_comm]; rfl
  have k' : ∏ i, η i ^ (m₀ + aux_sym_6987 g b) i = (∏ i, η i ^ (m₀ + aux_sym_6987 g a) i) * ∏ i, η i ^ (aux_sym_6987 g b - aux_sym_6987 g a) i := by
    rw [← ad, add_add_sub_cancel]
  have z := nz (aux_sym_6987 g b - aux_sym_6987 g a)
  generalize ∏ i, η i ^ (aux_sym_6987 g b - aux_sym_6987 g a) i = κ at k k' z
  have := aux_sym_6145 (y * transvection b a (t / κ)) (by
    have := congrArg (· * transvection a b (-t)) e
    simp only [mul_assoc, transvection_mul_transvection_same _ _ ne, add_neg_cancel, transvection_zero, mul_one] at this
    rw [transpose_mul, mul_assoc, mul_assoc, this]
    ext i j
    simp only [transvection, transpose_add, transpose_one, transpose_single, mul_add, add_mul, mul_one, one_mul, ← mul_assoc,
      single_mul_mul_single, diagonal_apply_ne _ ne.symm, Matrix.add_apply, mul_diagonal, diagonal_mul, single_apply]
    grind)
  rw [← mul_one y, ← transvection_zero b a, ← add_neg_cancel (t / κ), ← transvection_mul_transvection_same _ _ ne.symm,
    ← mul_assoc y, eq_of_matrix_complex_lem_125 w c aux_sym_1303.symm, transpose_mul, mul_assoc _ _ᵀ, mul_assoc, ← mul_assoc _ (AuxNs30 A ϖ s g x), this]
  simp only [transpose_add, transpose_one, transpose_smul, aux_eq_lem_3186, mul_add, add_mul, mul_one, one_mul, smul_mul_assoc,
    mul_smul_comm, ← mul_assoc, k, diagonal_smul]
  simp only [mul_assoc, aux_sym_6544, mul_zero, smul_zero]
  match_scalars <;> field_simp <;> ring

omit w c
theorem aux_sym_18 : auxDef_8735 := by
  intro r A ϖ s col E η μ w hη _ I' π n g ⟨⟨c, _, h_step_857⟩, ⟨m₀, h₀, e₀, s₀⟩, sep, iso⟩ cn
  have aux_sym_5940 : ∀ i, (η i : ℂ) ≠ 0 := fun i => Complex.ofReal_ne_zero.2 (left_ne_zero_of_mul (hη i).2.ne')
  have c₀ : aux_sym_78 A ϖ g m₀ = {0} := Finset.ext fun k => by
    have a := fun i => (s₀ i).symm.trans (aux_mem_lem_685 w c h₀ i)
    have b := a ⟨0, by omega⟩
    induction k using Fin.induction with
    | zero => simp at b; grind
    | succ i ih => have := a i; simp at this ih ⊢; grind
  have o : ∀ m a b, aux_sym_9748 I' (m + (aux_sym_6987 g b - aux_sym_6987 g a)) = aux_sym_9748 I' m := fun m a b => aux_eq_lem_4078.trans (add_eq_left.2 (sum_eq_zero
    fun j u => aux_eq_zero_lem_1717 j fun v => mem_compl.1 u (forall_mem_image (p := (· ∈ I')).2 (fun i _ => h_step_857 i) j v)))
  have o' : ∀ m k, aux_sym_9748 I' (m + aux_sym_6987 g k) = aux_sym_9748 I' m := fun m k => by simpa [aux_eq_zero_lem_2065] using o m 0 k
  let U' : Finset s := {p | Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1}
  have mU : ∀ p, p ∈ U' ↔ Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1 := by simp [U']
  have aux_sym_7769 : ∀ p ∈ U', ∃ k, ∃ m ∈ s, (Even (aux_sym_9748 I' m + π) ∧ aux_sym_78 A ϖ g m = {0}) ∧ aux_sym_78 A ϖ g p = {k} ∧ p.1 = m + aux_sym_6987 g k := fun p u => by
    obtain ⟨k, e⟩ := card_eq_one.1 ((mU p).1 u).2
    exact ⟨k, _, (aux_eq_lem_5606 w c p.2 e 0).1, ⟨(o _ _ _).symm ▸ ((mU p).1 u).1, (aux_eq_lem_5606 w c p.2 e 0).2⟩, e, by simp [aux_eq_zero_lem_2065]⟩
  have pB : ∀ m ∈ s, Even (aux_sym_9748 I' m + π) → aux_sym_78 A ϖ g m = {0} → aux_decl_188 U' * aux_sym_1872 s g m = aux_sym_1872 s g m := fun m a b e => Matrix.ext fun p k => by
    rw [aux_decl_188, diagonal_mul, aux_sym_1872, of_apply]
    by_cases q : p.1 = m + aux_sym_6987 g k
    · rw [if_pos ((mU p).2 (by rw [q, o', (aux_sym_151 w c a e k).2]; exact ⟨b, rfl⟩)), one_mul]
    · rw [if_neg q, mul_zero]
  have aux_sym_4323 : ∀ C, aux_sym_1951 (aux_decl_370 A ϖ s col (univ.image g)) C → ∀ p q, C p q ≠ 0 → aux_sym_78 A ϖ g p = aux_sym_78 A ϖ g q := fun C k p q z =>
    aux_eq_lem_14216 fun i => (w.aux_eq_zero_lem_1647 (k _ (aux_mem_lem_2361 (w.aux_lem_3710 (mem_image_of_mem g (mem_univ i))).2)) z).1
  have h_step_24890 : aux_sym_1951 (aux_decl_370 A ϖ s col (univ.image g)) (aux_decl_188 U') := aux_lem_2951 w fun a b ne => (eq_of_complex_lem_952 fun p q e => by
    have := (aux_lem_30114 w c p.2 ne).1 (e ▸ q.2)
    simp only [mU, e, o, aux_lem_19389 w c p.2 ne (e ▸ q.2), card_insert_of_notMem (mt mem_of_mem_erase this.2), card_erase_add_one this.1]).symm
  let u : Fin (n + 1) → s := fun k => ⟨_, (aux_sym_151 w c h₀ c₀ k).1⟩
  have aux_sym_3452 : ∀ x : aux_sym_9930 s, x.submatrix u u = (aux_sym_1872 s g m₀)ᵀ * x * aux_sym_1872 s g m₀ := fun x => Matrix.ext fun a b =>
    ((aux_sym_8287 w c h₀ c₀ _ a b).trans ((congrFun₂ (transpose_mul xᵀ _) a _).symm.trans (aux_sym_8287 w c h₀ c₀ _ _ a))).symm
  refine ⟨U', ⟨fun p a => aux_lem_25174.2 ((mU p).1 a).1, h_step_24890, fun C k => aux_lem_11769 fun p q z => ?_, fun X m z => ?_⟩, fun σ C k =>
    aux_lem_11769 fun p q z => ?_, AuxNs30 A ϖ s g (of fun a b => .X (u a, u b)), ?_⟩
  · have a := fun j m => (w.aux_eq_zero_lem_1647 (k _ (aux_mem_lem_2361 (w.aux_lem_3710 (i := j) m).2)) z).1
    have := sep _ p.2 _ q.2 a
    simp only [mU, aux_eq_lem_14216 fun i => a _ (h_step_857 i)]
    grind
  · refine (((w.aux_sym_10448 cn).min (_ ⊓ LinearMap.ker (LinearMap.mulRight ℂ (aux_decl_188 U'))) inf_le_left fun Y a Z b => ⟨w.aux_decl_27 Y a Z b.1, ?_⟩).resolve_right
      fun e => ?_).le ⟨m, z⟩
    · show (Y * Z - Z * Y) * aux_decl_188 U' = 0
      rw [sub_mul, mul_assoc, mul_assoc, ← h_step_24890 Y a, ← mul_assoc Z, show Z * aux_decl_188 U' = 0 from b.2, mul_zero, zero_mul, sub_zero]
    · have := congrFun₂ (e.ge (aux_mem_lem_2361 (w.aux_lem_3710 (mem_image_of_mem g (mem_univ ⟨0, by omega⟩))).2)).2 ⟨m₀, h₀⟩ ⟨m₀, h₀⟩
      simp [complex_eq_lem_616, aux_decl_188, mU, e₀, c₀, s₀ _] at this
  · simp only [aux_decl_188, mul_diagonal, diagonal_mul, mul_ne_zero_iff, ite_ne_right_iff] at z
    obtain ⟨⟨aux_sym_5336, m, a1, a2, a3, aux_sym_6438⟩, l, m', aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087⟩ := And.intro (aux_sym_7769 p z.1.1.1) (aux_sym_7769 q z.2.1)
    have st : ∀ m ∈ s, aux_sym_78 A ϖ g m = {0} → Std A ϖ g 0 m := fun m a e i => by simp [aux_mem_lem_685 w c a, e]
    simp only [aux_sym_6438, aux_sym_9087, add_dotProduct, singleton_injective (a3.symm.trans ((aux_sym_4323 C k p q z.1.2).trans aux_sym_5404)),
      iso _ ⟨σ, rfl⟩ m a1 m' aux_sym_8407 a2.1 aux_sym_6691.1 (st m a1 a2.2) (st m' aux_sym_8407 aux_sym_6691.2)]
  intro G
  have h_step_37178 : ∀ x, G x = AuxNs30 A ϖ s g (x.submatrix u u) := fun x => Matrix.ext fun p q => by
    simp only [G, AuxNs30, map_apply, of_apply]
    split_ifs
    · refine (aux_eq_lem_11206 (MvPolynomial.aeval (R := ℤ) fun i : s × s => x i.1 i.2).toRingHom _ _ _).trans ?_
      congr 1
      ext a b
      simp
    · exact map_zero _
  simp only [h_step_37178]
  refine ⟨by rw [aux_sym_3452, Matrix.mul_one, aux_sym_5487 w c h₀ c₀, matrix_complex_eq_lem_54 w c], fun x x1 aux_sym_9368 aux_sym_9616 aux_sym_647 => ?_⟩
  have h_step_35227 : ∀ m ∈ s, Even (aux_sym_9748 I' m + π) → aux_sym_78 A ϖ g m = {0} → x * aux_sym_1872 s g m = aux_sym_1872 s g m * x.submatrix u u := fun m a b e => by
    have t := congrArg transpose (pB _ h₀ e₀ c₀)
    rw [transpose_mul, aux_decl_188, diagonal_transpose] at t
    have := congrArg (· * aux_sym_1872 s g m₀) (aux_sym_9368 (aux_sym_1872 s g m * (aux_sym_1872 s g m₀)ᵀ) (aux_lem_2951 w fun a' b' ne => by
      rw [← Matrix.mul_assoc, aux_sym_4453 w c a e ne, Matrix.mul_assoc, ← aux_eq_lem_3186, ← transpose_mul, aux_sym_4453 w c h₀ c₀ ne.symm, transpose_mul,
        transpose_single, Matrix.mul_assoc]))
    rw [← Matrix.mul_assoc (aux_decl_188 U'), pB m a b e, Matrix.mul_assoc (aux_sym_1872 s g m), aux_decl_188, t] at this
    simpa only [aux_sym_3452, Matrix.mul_assoc, aux_sym_5487 w c h₀ c₀, Matrix.mul_one] using this.symm
  have d1 : (x.submatrix u u).det = 1 := by
    refine aux_sym_647 _ (Set.mem_of_eq_of_mem (det_eq_prod_roots_charpoly _) (multiset_prod_mem (S := Submonoid.closure _) _
      fun t a => Submonoid.subset_closure ?_)) ?_
    · obtain ⟨v, v0, v1⟩ := exists_mulVec_eq_zero_iff.2 ((eval_charpoly _ t).symm.trans (Polynomial.isRoot_of_mem_roots a))
      refine fun k => v0 ?_
      rw [← one_mulVec v, ← aux_sym_5487 w c h₀ c₀, ← mulVec_mulVec, mulVec_injective_iff_isUnit.2 k (a₁ := aux_sym_1872 s g m₀ *ᵥ v) (a₂ := 0) (by
        rw [mulVec_mulVec, Matrix.sub_mul, h_step_35227 _ h₀ e₀ c₀, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
          smul_eq_mul_diagonal, ← Matrix.mul_sub, ← mulVec_mulVec, mulVec_zero]
        exact (congrArg _ v1).trans (mulVec_zero _)), mulVec_zero]
    let M := {p : s // Even (aux_sym_9748 I' p.1 + π) ∧ aux_sym_78 A ϖ g p = {0}}
    let e : Fin (n + 1) × M → {p : s // Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1} := fun z => ⟨⟨_, (aux_sym_151 w c z.2.1.2 z.2.2.2 z.1).1⟩,
      (o' _ _).symm ▸ z.2.2.1, congrArg card (aux_sym_151 w c z.2.1.2 z.2.2.2 z.1).2⟩
    have aux_sym_1143 : ∀ (a b : M) k l, a.1.1 + aux_sym_6987 g k = b.1.1 + aux_sym_6987 g l ↔ l = k ∧ a = b := fun a b k l => ⟨fun z => by
      obtain rfl := singleton_injective ((aux_sym_151 w c a.1.2 a.2.2 k).2.symm.trans ((congrArg _ z).trans (aux_sym_151 w c b.1.2 b.2.2 l).2))
      exact ⟨rfl, Subtype.ext (Subtype.ext (add_right_cancel z))⟩, fun z => by rw [z.1, z.2]⟩
    have aux_sym_3929 : ∀ p q : s, ¬ (Even (aux_sym_9748 I' q.1 + π) ∧ #(aux_sym_78 A ϖ g q) = 1) → x p q = (1 : aux_sym_9930 s) p q := fun p q z => by
      have := congrFun₂ (x1.trans (one_mul _).symm) p q
      rwa [aux_decl_188, ← diagonal_one, diagonal_sub, mul_diagonal, mul_diagonal, if_neg (mt (mU q).1 z), sub_zero, mul_one, mul_one] at this
    rw [twoBlockTriangular_det' x _ fun p a q b => (aux_sym_3929 p q b).trans (one_apply_ne fun z => b (z ▸ a)),
      show x.toSquareBlockProp (fun p : s => ¬ (Even (aux_sym_9748 I' p.1 + π) ∧ #(aux_sym_78 A ϖ g p) = 1)) = 1 from Matrix.ext fun p q =>
        (aux_sym_3929 _ _ q.2).trans (if_congr Subtype.ext_iff.symm rfl rfl), det_one,
      mul_one, ← det_submatrix_equiv_self (Equiv.ofBijective e ⟨fun a b z => have := (aux_sym_1143 _ _ _ _).1 (congrArg (·.1.1) z)
        Prod.ext this.1.symm this.2, fun p => let ⟨k, m, a1, a2, _, aux_sym_6438⟩ := aux_sym_7769 _ ((mU _).2 p.2)
          ⟨(k, ⟨⟨m, a1⟩, a2⟩), Subtype.ext (Subtype.ext aux_sym_6438.symm)⟩⟩)] at aux_sym_9616
    refine isOfFinOrder_iff_pow_eq_one.2 ⟨#(univ : Finset M), card_pos.2 ⟨⟨⟨m₀, h₀⟩, e₀, c₀⟩, mem_univ _⟩, ?_⟩
    rw [← prod_const, ← det_blockDiagonal fun _ : M => x.submatrix u u]
    refine (congrArg det (Matrix.ext fun a b => Eq.trans ?_ ((congrFun₂ (h_step_35227 _ b.2.1.2 b.2.2.1 b.2.2.2) (e a).1 b.1).symm.trans
      (aux_sym_8287 w c b.2.1.2 b.2.2.2 x _ b.1)))).trans aux_sym_9616
    simp [mul_apply, aux_sym_1872, e, aux_sym_1143, ite_and, blockDiagonal_apply]
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364⟩ := submodule_complex_eq_of_matrix_lem_2 w c aux_sym_5940 m₀ _ d1
  refine ⟨Matrix.ext fun p q => ?_, p2, aux_sym_838, fun y e => aux_sym_2364 _ ?_⟩
  · rw [aux_decl_188, mul_diagonal, mul_diagonal]
    split_ifs with a
    · obtain ⟨k, m, a1, a2, -, aux_sym_6438⟩ := aux_sym_7769 q a
      rw [show q = ⟨_, (aux_sym_151 w c a1 a2.2 k).1⟩ from Subtype.ext aux_sym_6438, ← aux_sym_8287 w c a1 a2.2 x, ← aux_sym_8287 w c a1 a2.2 (AuxNs30 A ϖ s g _),
        p1 m a1 a2.2, h_step_35227 m a1 a2.1 a2.2]
    · simp
  have hB : (aux_sym_1872 s g m₀ * diagonal fun k => ∏ i, (η i : ℂ) ^ (m₀ + aux_sym_6987 g k) i) = (diagonal fun p : s => ∏ i, (η i : ℂ) ^ p.1 i) *
      aux_sym_1872 s g m₀ := Matrix.ext fun p k => by
    simp only [mul_diagonal, diagonal_mul, aux_sym_1872, of_apply]
    split_ifs with a <;> simp [*]
  rw [transpose_submatrix, aux_sym_3452 yᵀ, Matrix.mul_assoc _ (aux_sym_1872 s g m₀), hB, Matrix.mul_assoc, Matrix.mul_assoc _ (aux_sym_1872 s g m₀),
    ← h_step_35227 _ h₀ e₀ c₀, Matrix.mul_assoc, ← Matrix.mul_assoc yᵀ, ← Matrix.mul_assoc (yᵀ * _), e, ← hB, ← Matrix.mul_assoc,
    aux_sym_5487 w c h₀ c₀, Matrix.one_mul]

end aux_sym_6671.aux_sym_5183
