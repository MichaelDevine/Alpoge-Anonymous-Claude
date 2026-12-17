import Proofs.MvPolynomial.MvpolyMatrixDetDefs12
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
variable {ν ρ : Fin l → ℤ} {Λ : AuxStruct24 l} {S S' S'' : Set (Fin l → ℤ)} {g g' u : aux_sym_5046 n R} {y h d : aux_sym_3583 n R} {k : ℕ}

variable (H R) in
def submoduleDef_96 (S : Set (Fin l → ℤ)) : Submodule R (aux_sym_3583 n R) where
  carrier := {y | ∀ i, H.wt i ∉ S → y i = 0}
  add_mem' := fun a b i h => by rw [Pi.add_apply, a i h, b i h, add_zero]
  zero_mem' := fun _ _ => rfl
  smul_mem' := fun c _ a i h => by rw [Pi.smul_apply, a i h, smul_zero]
variable (H R) in
def aux_sym_7328 (S : Set (Fin l → ℤ)) : Submonoid (aux_sym_5046 n R) where
  carrier := {g | ∀ y ∈ submoduleDef_96 H R S, g *ᵥ y ∈ submoduleDef_96 H R S}
  one_mem' := fun y a => by rwa [one_mulVec]
  mul_mem' := fun a b y c => by rw [← mulVec_mulVec]; exact a _ (b y c)
theorem aux_mem_lem_393 {b} (e : H.wt b ∈ S) : Pi.single b (1 : R) ∈ submoduleDef_96 H R S := fun _ f => Pi.single_eq_of_ne (fun g => f (by rwa [g])) _
theorem aux_mem_lem_1849 (e : ∀ a b, H.wt a ∉ S' → H.wt b ∈ S → g a b = 0) (hy : y ∈ submoduleDef_96 H R S) : g *ᵥ y ∈ submoduleDef_96 H R S' := fun a f =>
  show ∑ b, g a b * y b = 0 from Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_left (e a b f c) _) fun c => mul_eq_zero_of_right _ (hy b c)
theorem aux_iff_lem_2092 : g ∈ aux_sym_7328 H R S ↔ ∀ a b, H.wt a ∉ S → H.wt b ∈ S → g a b = 0 :=
  ⟨fun e a b c f => by simpa using e _ (aux_mem_lem_393 f) a c, fun e _ => aux_mem_lem_1849 e⟩
theorem aux_sym_3569 (hg : g ∈ AuxStruct242 H R S) (hy : y ∈ submoduleDef_96 H R S') (e : ∀ v ∈ S, ∀ w ∈ S', v + w ∈ S'') : g *ᵥ y ∈ submoduleDef_96 H R S'' :=
  aux_mem_lem_1849 (fun a b c f => hg a b fun t => c (sub_add_cancel (H.wt a) _ ▸ e _ t _ f)) hy
theorem aux_mem_lem_1090 (S) (y : aux_sym_3583 n R) : ∃ v ∈ submoduleDef_96 H R S, v - y ∈ submoduleDef_96 H R Sᶜ ∧ ∀ S', y ∈ submoduleDef_96 H R S' → v ∈ submoduleDef_96 H R S' := by
  classical
  exact ⟨fun i => if H.wt i ∈ S then y i else 0, fun i a => if_neg a, fun i a => by simp [not_not.1 a], fun S' a i b => by simp [a i b]⟩
theorem aux_eq_zero_lem_980 (a : y ∈ submoduleDef_96 H R S) (b : y ∈ submoduleDef_96 H R Sᶜ) : y = 0 := funext fun i => (em _).elim (fun c => b i (not_not.2 c)) (a i)
def aux_sym_10112 (ν : Fin l → ℤ) : Set (Fin l → ℤ) := {v | 0 < v ⬝ᵥ ν}
def aux_sym_10149 (ν : Fin l → ℤ) : AddSubmonoid (Fin l → ℤ) where
  carrier := {v | 0 ≤ v ⬝ᵥ ν}
  zero_mem' := (zero_dotProduct ν).ge
  add_mem' := fun {a b} c e => (add_nonneg c e).trans_eq (add_dotProduct a b ν).symm
theorem aux_mem_lem_1906 (hg : g ∈ AuxStruct242 H R (aux_sym_10149 ν)) : g ∈ aux_sym_7328 H R (aux_sym_10112 ν) ∧ g ∈ aux_sym_7328 H R (aux_sym_10112 (-ν))ᶜ :=
  ⟨fun _ a => aux_sym_3569 hg a fun v b w c => (add_pos_of_nonneg_of_pos b c).trans_eq (add_dotProduct v w ν).symm,
    fun _ a => aux_sym_3569 hg a fun v b w c => by
      have : 0 ≤ v ⬝ᵥ ν := b
      simp only [aux_sym_10112, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg, add_dotProduct] at c ⊢; omega⟩
theorem AuxStruct77.mem_of_subring_lem_8 (γ : AuxStruct77 H R) {A : Subring R} (hu : u ∈ aux_sym_10408 H Λ A ν) : u ∈ AuxStruct242 H R (aux_sym_10149 ν) := (γ.aux_le_lem_4187 (fun _ _ a => a.2.le) hu).2

theorem aux_sym_4640 (hy : y ∈ submoduleDef_96 H R S) {a} (e : -H.wt a ∉ S) : (aux_sym_9261 H.L R *ᵥ y) a = 0 := by
  rw [← single_one_dotProduct a (_ *ᵥ _), trace_eq_lem_82]
  exact Finset.sum_eq_zero fun b _ => aux_mem_lem_1909 (S'' := {0}ᶜ) (aux_mem_lem_2560 (S := {H.wt a}) rfl) (aux_sym_3170 hy)
    (by rintro _ rfl w c f; exact e (eq_neg_of_add_eq_zero_right f ▸ c)) b b (by simp)
theorem AuxStruct77.aux_sym_1099 (γ : AuxStruct77 H R) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (s : ∀ w, w ∈ S' ↔ -w ∉ S) (k : g' ∈ aux_sym_7328 H R S') : g ∈ aux_sym_7328 H R S := fun y hy => by
  obtain ⟨v, v1, v2, -⟩ := aux_mem_lem_1090 (H := H) S (g *ᵥ y)
  rwa [← sub_eq_zero.1 (mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).2 γ.aux_sym_9261) (a₂ := 0) (funext fun a => ?_) : v - g *ᵥ y = 0)]
  rw [mulVec_zero, Pi.zero_apply]
  by_cases f : -H.wt a ∈ S
  · exact aux_sym_4640 v2 (not_not.2 f)
  rw [mulVec_sub, Pi.sub_apply, aux_sym_4640 v1 f, zero_sub, neg_eq_zero, ← single_one_dotProduct a (_ *ᵥ _), ← one_mulVec (Pi.single a (1 : R)), ← e,
    ← mulVec_mulVec, ← vecMul_transpose g, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, hm.aux_sym_9261 e]
  exact Finset.sum_eq_zero fun b _ => (em _).elim (fun c => mul_eq_zero_of_right _ (aux_sym_4640 hy ((s _).1 c)))
    fun c => mul_eq_zero_of_left (k _ (aux_mem_lem_393 ((s _).2 f)) b c) _

theorem AuxStruct77.aux_sym_4048 (γ : AuxStruct77 H R) (hy : y ∈ submoduleDef_96 H R (aux_sym_326 Λ ν k)) : ∃ u ∈ aux_sym_10408 H Λ ⊤ ν, u - 1 - ad H.L R y ∈ AuxStruct242 H R (aux_sym_326 Λ ν (k + 1)) := by
  classical
  have hS : ∀ v ∈ (Λ : Set (Fin l → ℤ)), ∀ w ∈ (Λ : Set (Fin l → ℤ)), v + w ∈ (Λ : Set (Fin l → ℤ)) := fun _ a _ b => add_mem a b
  let s := Finset.univ.filter fun i => H.wt i ∈ aux_sym_326 Λ ν 0
  have h1 : ∀ i ∈ s.toList, H.wt i ∈ aux_sym_326 Λ ν 0 := by simp [s]
  have := (γ.sum_mem_lem_25 hS h1 0 hy).2
  rw [zero_add, show F H s.toList (0 : aux_sym_3583 n R) = 1 by simp [F, aux_eq_lem_213], ← List.sum_toFinset _ s.nodup_toList,
    Finset.sum_subset (Finset.subset_univ _) fun i _ c => by
      rw [hy i fun a => c (by simpa [s] using ⟨a.1, (Int.natCast_nonneg k).trans_lt a.2⟩), zero_smul], ← aux_eq_lem_13733] at this
  exact ⟨_, γ.aux_sym_2245.2 (γ.aux_eq_lem_978 hS h1 y).1, this⟩
theorem AuxStruct77.aux_sym_4255 (γ : AuxStruct77 H R) (hd : ad H.L R h = diagonal d) (h0 : h ∈ submoduleDef_96 H R {0}) (hu : ∀ a, H.wt a ∈ aux_sym_326 Λ ν 0 → IsUnit (d a))
    (hy : y - h ∈ submoduleDef_96 H R (aux_sym_326 Λ ν 0)) : ∃ u ∈ aux_sym_10408 H Λ ⊤ ν, u *ᵥ y = h := by
  have : ∀ k, ∃ u ∈ aux_sym_10408 H Λ ⊤ ν, u *ᵥ y - h ∈ submoduleDef_96 H R (aux_sym_326 Λ ν k) := fun k => by
    induction k with
    | zero => exact ⟨1, one_mem _, by rwa [one_mulVec]⟩
    | succ k ih =>
      obtain ⟨u, u1, aux_sym_8753⟩ := ih
      obtain ⟨w, hw⟩ : ∃ w, u *ᵥ y = h + w := ⟨_, (add_sub_cancel _ _).symm⟩
      rw [hw, add_sub_cancel_left] at aux_sym_8753
      obtain ⟨t, t1, t2⟩ := γ.aux_sym_4048 (y := fun a => Ring.inverse (d a) * w a) fun a b => mul_eq_zero_of_right _ (aux_sym_8753 a b)
      refine ⟨_, mul_mem t1 u1, ?_⟩
      convert add_mem (aux_sym_3569 t2 h0 (by rintro v a _ rfl; rwa [add_zero])) (aux_sym_3569 (γ.aux_sym_2245.1 t1).2 aux_sym_8753 fun v a z b =>
        (⟨add_mem a.1 b.1, by have := a.2; have := b.2; rw [add_dotProduct]; push_cast; omega⟩ : _ ∈ aux_sym_326 Λ ν (k + 1))) using 1
      rw [← mulVec_mulVec, hw, sub_mulVec _ (ad _ _ _), aux_eq_lem_10312, hd, show diagonal d *ᵥ _ = w from funext fun a => ?_]
      · simp only [sub_mulVec, one_mulVec, mulVec_add]; abel
      by_cases f : H.wt a ∈ aux_sym_326 Λ ν k
      · rw [mulVec_diagonal, Ring.mul_inverse_cancel_left _ _ (hu a ⟨f.1, (Int.natCast_nonneg k).trans_lt f.2⟩)]
      · simp [mulVec_diagonal, aux_sym_8753 a f]
  obtain ⟨k, hk⟩ := Finite.exists_le fun a => (H.wt a ⬝ᵥ ν).toNat
  exact (this k).imp fun u a => ⟨a.1, sub_eq_zero.1 (funext fun b => a.2 b fun c => by have := c.2; have := hk b; omega)⟩
theorem aux_sym_8465.aux_decl_305 (γ : aux_sym_8465 H R) : ∃ h d : aux_sym_3583 n R, ad H.L R h = diagonal d ∧ h ∈ submoduleDef_96 H R {0} ∧ (∀ a, H.wt a ≠ 0 → IsUnit (d a)) ∧
    ∀ a b, H.wt a ≠ H.wt b → IsUnit (d a - d b) := by
  obtain ⟨μ, hμ⟩ := γ.sep
  obtain ⟨h, e⟩ := γ.aux_decl_300 (aux_eq_lem_6703 fun k => (μ k : R))
  refine ⟨h, fun a => ((H.wt a ⬝ᵥ μ : ℤ) : R), by simp [← e, aux_sym_92, dotProduct], fun _ => γ.aux_decl_429 (e ▸ aux_mem_lem_1427 _), fun a f => ?_,
    fun a b f => by simpa using hμ a b f⟩
  obtain ⟨b, _, _, c⟩ := γ.aux_sym_8325.aux_lem_22895 f
  have := hμ a b fun t => by have := c.aux_sym_4350; rw [← t, c.two] at this; omega
  rw [c.aux_sym_191, neg_dotProduct, sub_neg_eq_add, ← two_mul, Int.cast_mul] at this
  exact isUnit_of_mul_isUnit_right this
theorem aux_sym_8465.aux_sym_302 (γ : aux_sym_8465 H R) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (hs : g ∈ AuxStruct242 H R Λ)
    (aux_sym_625 : ∀ v, ∃ y ∈ submoduleDef_96 H R (aux_sym_10112 ν)ᶜ, g *ᵥ y - v ∈ submoduleDef_96 H R (aux_sym_10112 ν)) (inj : ∀ y ∈ submoduleDef_96 H R (aux_sym_10112 ν)ᶜ, g *ᵥ y ∈ submoduleDef_96 H R (aux_sym_10112 ν) → y = 0) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ ν, ∃ u' ∈ aux_sym_10408 H Λ ⊤ ν, u * u' = 1 ∧ u * g ∈ aux_sym_7328 H R (aux_sym_10112 ν)ᶜ ∧ g' * u' ∈ aux_sym_7328 H R (aux_sym_10112 ν)ᶜ := by
  obtain ⟨h, d, hd, h0, d1, d2⟩ := γ.aux_decl_305
  obtain ⟨aux_sym_3129, a1, a2⟩ := aux_sym_625 h
  obtain ⟨y, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_mem_lem_1090 (H := H) Λ aux_sym_3129
  obtain ⟨u, u1, aux_sym_8753⟩ := γ.aux_sym_4255 (y := g *ᵥ y) (Λ := Λ) (ν := ν) hd h0 (fun a f => d1 a (aux_ne_zero_lem_181 f)) fun a f => by
    by_cases t : H.wt a ∈ Λ
    · rw [← sub_add_cancel y aux_sym_3129, mulVec_add, add_sub_assoc, Pi.add_apply, a2 a fun c => f ⟨t, c⟩, add_zero]
      exact aux_sym_3569 (S'' := (Λ : Set _)ᶜ) hs aux_sym_6691 (fun v c w p q => p ((add_mem_cancel_left c).1 q)) a (not_not.2 t)
    · rw [Pi.sub_apply, aux_sym_3569 hs aux_sym_8407 (fun _ p _ q => add_mem p q) a t, h0 a fun c => t (c ▸ zero_mem Λ), sub_zero]
  obtain ⟨u', aux_sym_10939, u4, h_step_45198⟩ := γ.aux_lem_11867 u1
  have e1 : g' * u' * (u * g) = 1 := by rw [mul_assoc, ← mul_assoc u', h_step_45198, one_mul, mul_eq_one_comm.1 e]
  have h_step_6050 : ∀ y ∈ submoduleDef_96 H R (aux_sym_10112 ν)ᶜ, (u * g) *ᵥ y ∈ submoduleDef_96 H R (aux_sym_10112 ν) → y = 0 := fun y a b => inj y a (by
    have := (aux_mem_lem_1906 (γ.mem_of_subring_lem_8 aux_sym_10939)).1 _ b
    rwa [mulVec_mulVec, ← mul_assoc, h_step_45198, one_mul] at this)
  have k : g' * u' ∈ aux_sym_7328 H R (aux_sym_10112 ν)ᶜ := aux_iff_lem_2092.2 fun a b p q => by
    obtain ⟨z, aux_sym_7014, aux_sym_619⟩ := aux_sym_625 (u' *ᵥ Pi.single b 1)
    replace aux_sym_619 := (aux_mem_lem_1906 (γ.mem_of_subring_lem_8 u1)).1 _ aux_sym_619
    rw [mulVec_sub, mulVec_mulVec, mulVec_mulVec, u4, one_mulVec] at aux_sym_619
    have aux_sym_2634 : ∀ s, ((u * g) *ᵥ (ad H.L R y *ᵥ z - d b • z)) s = (d s - d b) * ((u * g) *ᵥ z - Pi.single b 1 : aux_sym_3583 n R) s := fun s => by
      rw [mulVec_sub, ((γ.aux_sym_2245.1 u1).1.mul hm).aux_sym_1028, ← mulVec_mulVec y, aux_sym_8753, hd, mulVec_smul]
      generalize (u * g) *ᵥ z = t
      by_cases f : s = b <;> simp [f, mulVec_diagonal, sub_mul]
    rw [h_step_6050 _ (sub_mem (aux_sym_3569 (aux_sym_3170 (aux_sym_5404 _ a1)) aux_sym_7014 fun v p w q => by
      simp only [aux_sym_10112, Set.mem_compl_iff, Set.mem_setOf_eq, add_dotProduct] at p q ⊢; omega) (Submodule.smul_mem _ _ aux_sym_7014))
      fun s f => by rw [aux_sym_2634, aux_sym_619 s f, mul_zero], mulVec_zero] at aux_sym_2634
    have := congrArg ((g' * u') *ᵥ ·) (sub_eq_zero.1 (aux_eq_zero_lem_980 aux_sym_619 fun s f =>
      (d2 s b fun t => f (t ▸ q)).mul_right_eq_zero.1 (aux_sym_2634 s).symm))
    simp only [mulVec_mulVec, e1, one_mulVec] at this
    simpa [aux_sym_7014 a p] using (congrFun this a).symm
  refine ⟨u, u1, u', aux_sym_10939, u4, fun z a => ?_, k⟩
  obtain ⟨v, v1, v2, -⟩ := aux_mem_lem_1090 (H := H) (aux_sym_10112 ν)ᶜ ((u * g) *ᵥ z)
  rwa [← sub_eq_zero.1 (h_step_6050 _ (sub_mem (k v v1) a) (by
    rwa [mulVec_sub, mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec, ← compl_compl (aux_sym_10112 ν)])), mulVec_mulVec, mul_eq_one_comm.1 e1, one_mulVec]

theorem aux_sym_10983 (f : Fin n → R) (e : ∀ b, H.wt b ∈ aux_sym_10112 (-ν) → f b = 0) : ∑ b, f b = ∑ b : {b // 0 ≤ H.wt b ⬝ᵥ ν}, f b := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun b => 0 ≤ H.wt b ⬝ᵥ ν) f,
    Finset.sum_eq_zero fun (b : {b // ¬0 ≤ H.wt b ⬝ᵥ ν}) _ => e b (by simpa [aux_sym_10112] using b.2), add_zero]
theorem aux_sym_5 {v : Fin l → ℤ} : v ∉ aux_sym_10112 (-ν) ↔ 0 ≤ v ⬝ᵥ ν := by simp [aux_sym_10112]
theorem aux_lem_3076 (e : g ∈ aux_sym_7328 H R (aux_sym_10112 (-ν)) ∨ g' ∈ aux_sym_7328 H R (aux_sym_10112 (-ν))ᶜ) : lead H ν (g * g') = lead H ν g * lead H ν g' := by
  rw [lead, lead, lead, ← det_mul]
  exact congrArg _ (Matrix.ext fun a b => aux_sym_10983 _ fun c f => e.elim (fun e => mul_eq_zero_of_left (aux_iff_lem_2092.1 e _ _ (aux_sym_5.2 a.2) f) _)
    fun e => mul_eq_zero_of_right _ (aux_iff_lem_2092.1 e _ _ (not_not.2 f) (aux_sym_5.2 b.2)))
theorem aux_lem_29572 : lead H ν (1 : aux_sym_5046 n R) = 1 := by rw [lead, submatrix_one _ Subtype.val_injective, det_one]
theorem aux_sym_10551 (e : g * g' = 1) (f : g ∈ aux_sym_7328 H R (aux_sym_10112 (-ν)) ∨ g ∈ aux_sym_7328 H R (aux_sym_10112 (-ν))ᶜ) : IsUnit (lead H ν g) :=
  f.elim (fun f => IsUnit.of_mul_eq_one _ (by rw [← aux_lem_3076 (Or.inl f), e, aux_lem_29572]))
    fun f => IsUnit.of_mul_eq_one_right _ (by rw [← aux_lem_3076 (Or.inr f), mul_eq_one_comm.1 e, aux_lem_29572])
theorem aux_lem_25841 {R' : Type} [CommRing R'] (φ : R →+* R') (g : aux_sym_5046 n R) : φ (lead H ν g) = lead H ν (φ.mapMatrix g) :=
  φ.map_det _
theorem aux_sym_8465.aux_sym_7269 (γ : aux_sym_8465 H R) (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (hs : g ∈ AuxStruct242 H R Λ) (hs' : g' ∈ AuxStruct242 H R Λ) (hl : IsUnit (lead H ν g)) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ (-ν), ∃ u' ∈ aux_sym_10408 H Λ ⊤ ν, ∃ m, Lie.AuxNs120 H.L m ∧ g = u * m * u' ∧
      ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0 := by
  have l1 := (isUnit_iff_isUnit_det _).2 hl
  have aux_sym_1247 : ∀ y ∈ submoduleDef_96 H R (aux_sym_10112 (-ν))ᶜ, ∀ a : {b // 0 ≤ H.wt b ⬝ᵥ ν}, (g *ᵥ y) a = (g.submatrix (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1)
      (fun i : {b // 0 ≤ H.wt b ⬝ᵥ ν} => i.1) *ᵥ fun b => y b) a := fun y p a => aux_sym_10983 _ fun b f => mul_eq_zero_of_right _ (p b (not_not.2 f))
  obtain ⟨u, u1, u', aux_sym_8753, aux_sym_10939, aux_sym_5336, aux_sym_5555⟩ := γ.aux_sym_302 (ν := -ν) hm e hs (fun v => by
      obtain ⟨y, hy⟩ := mulVec_surjective_iff_isUnit.2 l1 fun b => v b
      have p : (fun b => if f : 0 ≤ H.wt b ⬝ᵥ ν then y ⟨b, f⟩ else 0) ∈ submoduleDef_96 H R (aux_sym_10112 (-ν))ᶜ := fun b f => dif_neg (mt aux_sym_5.2 f)
      refine ⟨_, p, fun a f => sub_eq_zero.2 ((aux_sym_1247 _ p ⟨a, aux_sym_5.1 f⟩).trans ?_)⟩
      rw [show (fun b : {b // 0 ≤ H.wt b ⬝ᵥ ν} => _) = y from funext fun b => dif_pos b.2]
      exact congrFun hy _)
    fun y p q => aux_eq_zero_lem_980 (fun a f => congrFun (mulVec_injective_of_isUnit l1 (a₁ := fun b => y b) (a₂ := 0) (funext fun b => by
      rw [← aux_sym_1247 y p, mulVec_zero]; exact q b (aux_sym_5.2 b.2))) ⟨a, aux_sym_5.1 f⟩) p
  have m1 := (γ.aux_sym_2245.1 u1).1.mul hm
  have e1 : u * g * (g' * u') = 1 := by rw [mul_assoc, ← mul_assoc g, e, one_mul, aux_sym_10939]
  have e2 := mul_eq_one_comm.1 e1
  have aux_sym_3657 := γ.aux_sym_1099 (S := aux_sym_10112 ν) m1 e1 (by simp [aux_sym_10112]) aux_sym_5555
  have aux_sym_9236 := γ.aux_sym_1099 (S := aux_sym_10112 ν) (m1.aux_decl_130 e1) e2 (by simp [aux_sym_10112]) aux_sym_5336
  obtain ⟨w, aux_sym_3055, w', aux_sym_2416, aux_sym_9490, aux_sym_4183, aux_sym_7150⟩ := γ.aux_sym_302 (ν := ν) (Λ := Λ) (m1.aux_decl_130 e1) e2
    (aux_mem_lem_1909 hs' (γ.aux_le_lem_5300 (aux_lem_27901 aux_sym_8753)).2 fun _ a _ b => add_mem a b) (fun v => by
      obtain ⟨y, a, b, -⟩ := aux_mem_lem_1090 (H := H) (aux_sym_10112 ν)ᶜ ((u * g) *ᵥ v)
      have := aux_sym_9236 _ (compl_compl (aux_sym_10112 ν) ▸ b)
      exact ⟨y, a, by rwa [mulVec_sub, mulVec_mulVec, e2, one_mulVec] at this⟩)
    fun y p q => aux_eq_zero_lem_980 (by have := aux_sym_3657 _ q; rwa [mulVec_mulVec, e1, one_mulVec] at this) p
  have aux_sym_1112 := m1.mul (γ.aux_sym_2245.1 aux_sym_2416).1
  have aux_sym_4648 := mul_eq_one_comm.1 aux_sym_9490
  have aux_sym_7858 : u * g * w' * (w * (g' * u')) = 1 := by rw [mul_assoc, ← mul_assoc w', aux_sym_4648, one_mul, e1]
  refine ⟨u', aux_sym_8753, w, aux_sym_3055, _, ⟨IsUnit.of_mul_eq_one _ aux_sym_7858, aux_sym_1112⟩, by
    rw [mul_assoc, mul_assoc, aux_sym_4648, mul_one, ← mul_assoc, mul_eq_one_comm.1 aux_sym_10939, one_mul], fun a b f => by_contra fun t => f ?_⟩
  have q := fun {S} (k : _ ∈ aux_sym_7328 H R S) (p : H.wt b ∈ S) => (by_contra fun c => t (aux_iff_lem_2092.1 k a b c p) : H.wt a ∈ S)
  have aux_sym_1323 := q aux_sym_7150
  have aux_sym_1492 := q (γ.aux_sym_1099 (S := aux_sym_10112 (-ν)) aux_sym_1112 aux_sym_7858 (by simp [aux_sym_10112]) aux_sym_4183)
  have aux_sym_4257 := q (mul_mem aux_sym_3657 (aux_mem_lem_1906 (γ.mem_of_subring_lem_8 aux_sym_2416)).1)
  have aux_sym_9620 := q (mul_mem aux_sym_5336 (aux_mem_lem_1906 (γ.mem_of_subring_lem_8 aux_sym_2416)).2)
  simp only [aux_sym_10112, Set.mem_compl_iff, Set.mem_setOf_eq, dotProduct_neg] at aux_sym_1323 aux_sym_1492 aux_sym_4257 aux_sym_9620
  rcases lt_trichotomy (H.wt b ⬝ᵥ ν) 0 with c | c | c
  · rw [Int.sign_eq_neg_one_of_neg c, Int.sign_eq_neg_one_of_neg (by omega)]
  · rw [c, show H.wt a ⬝ᵥ ν = 0 by omega]
  · rw [Int.sign_eq_one_of_pos c, Int.sign_eq_one_of_pos (aux_sym_4257 c)]
theorem AuxStruct77.aux_sym_8585 (γ : AuxStruct77 H R) {A : Subring R} {u' m : aux_sym_5046 n R} (hu : u ∈ aux_sym_10408 H Λ A (-ν)) (hu' : u' ∈ aux_sym_10408 H Λ A ν) (hm : IsUnit m)
    (e : ∀ a b, (H.wt a ⬝ᵥ ν).sign ≠ (H.wt b ⬝ᵥ ν).sign → m a b = 0) : IsUnit (lead H ν (u * m * u')) := by
  have aux_sym_5336 := (aux_mem_lem_1906 (γ.mem_of_subring_lem_8 hu)).1
  have aux_sym_5555 := (aux_mem_lem_1906 (γ.mem_of_subring_lem_8 hu')).2
  rw [aux_lem_3076 (Or.inr aux_sym_5555), aux_lem_3076 (Or.inl aux_sym_5336)]
  exact ((aux_sym_10551 (γ.aux_lem_11867 hu).choose_spec.2.1 (Or.inl aux_sym_5336)).mul (aux_sym_10551 hm.exists_right_inv.choose_spec (Or.inl
    (aux_iff_lem_2092.2 fun a b p q => e a b fun t => (aux_sym_5.1 p).not_gt (Int.sign_eq_neg_one_iff_neg.1 (t.trans
      (Int.sign_eq_neg_one_of_neg (by simpa [aux_sym_10112] using q)))))))).mul (aux_sym_10551 (γ.aux_lem_11867 hu').choose_spec.2.1 (Or.inr aux_sym_5555))

theorem sum_eq_lem_816 (hy : y ∈ submoduleDef_96 H R {0}) : ad H.L R y = diagonal fun a => ∑ i, y i * H.L.c i a a := by
  ext a b
  by_cases e : a = b
  · simp [e, ad, Matrix.sum_apply]
  rw [diagonal_apply_ne _ e, ad, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun i _ => (em (H.wt i = 0)).elim (fun f => ?_) fun f => by simp [hy i f]
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (H.aux_sym_5874 i b f)
  simp [show H.L.c i a b = 0 by simpa [aux_sym_7816, e] using (congrFun hz a).symm]
theorem AuxStruct77.aux_eq_lem_13735 (γ : AuxStruct77 H R) (hu : u ∈ aux_sym_10408 H Λ ⊤ ν) (hy : y ∈ submoduleDef_96 H R {0}) {a} (e : H.wt a = 0) : (u *ᵥ y) a = y a := by
  simpa [sub_mulVec, sub_eq_zero] using aux_sym_3569 (γ.aux_sym_2245.1 hu).2 hy (by rintro v b _ rfl; rwa [add_zero]) a fun c => aux_ne_zero_lem_181 c e
theorem aux_sym_8465.aux_sym_6874 (γ : aux_sym_8465 H R) {R' : Type} [CommRing R'] (φ : R →+* R') [IsLocalHom φ] (r : ∀ a, H.wt a ≠ 0 → H.wt a ⬝ᵥ ρ ≠ 0)
    (hm : aux_sym_10576 H.L g) (e : g * g' = 1) (hs : g ∈ AuxStruct242 H R Λ) (hs' : g' ∈ AuxStruct242 H R Λ) (h1 : φ.mapMatrix g = 1) :
    ∃ u ∈ aux_sym_10408 H Λ ⊤ (-ρ), ∃ u' ∈ aux_sym_10408 H Λ ⊤ ρ, ∃ m, Lie.AuxNs120 H.L m ∧ g = u * m * u' ∧ m ∈ AuxStruct242 H R {0} := by
  obtain ⟨u, u1, w, aux_sym_3055, m, m1, rfl, aux_sym_1112⟩ := γ.aux_sym_7269 (ν := ρ) hm e hs hs' (isUnit_of_map_unit φ _ (by rw [aux_lem_25841, h1, aux_lem_29572]; exact isUnit_one))
  refine ⟨u, u1, w, aux_sym_3055, m, m1, rfl, fun a b f => ?_⟩
  obtain ⟨h, d, hd, h0, -, d2⟩ := γ.aux_decl_305
  obtain ⟨w', aux_sym_2416, aux_sym_9490, -⟩ := γ.aux_lem_11867 aux_sym_3055
  have h2 : m *ᵥ h ∈ submoduleDef_96 H R {0} := aux_mem_lem_1849 (fun a b p q => aux_sym_1112 a b (by simpa [show H.wt b = 0 from q] using r a p)) h0
  have h3 : ∀ i, φ ((m *ᵥ h) i) = φ (h i) := fun i => (em (H.wt i = 0)).elim (fun c => by
    rw [← γ.aux_eq_lem_13735 u1 h2 c, ← γ.aux_eq_lem_13735 aux_sym_2416 h0 c, mulVec_mulVec, ← mul_one (u * m), ← aux_sym_9490, ← mul_assoc, ← mulVec_mulVec,
      φ.map_mulVec, ← φ.mapMatrix_apply, h1, one_mulVec, Function.comp]) fun c => by rw [h2 i c, h0 i c]
  have h4 := congrFun₂ (m1.2 h) a b
  rw [sum_eq_lem_816 h2, hd, mul_diagonal, diagonal_mul, mul_comm, eq_comm, ← sub_eq_zero, ← sub_mul] at h4
  refine (isUnit_of_map_unit φ _ ?_).mul_right_eq_zero.1 h4
  convert (d2 a b (sub_ne_zero.1 f)).map φ using 1
  simp only [map_sub, congrFun (diagonal_injective (hd.symm.trans (sum_eq_lem_816 h0))) a, map_sum, map_mul, h3]

end aux_sym_6671.aux_sym_5566
