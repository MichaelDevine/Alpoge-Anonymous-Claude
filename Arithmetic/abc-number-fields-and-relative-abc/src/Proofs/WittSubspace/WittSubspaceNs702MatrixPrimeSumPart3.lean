import Proofs.WittSubspace.WittSubspaceNs702MatrixZmod6Part2

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs702
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs1650 Arithmetic2.AllDegreesForm
open PlacedTensorLiouville.MatrixLinearNs370 (AlgClosureLoc6 IsSubmoduleIffPred42 MatrixLinearNs806 convexMeasureDef_40 primeZmodDef_40 ConvexMeasureNs90 Core)

namespace WittSubspaceNs1150

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixPrimeSumDef {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem sum_zmod_eq_lem_14 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → towerBound → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((matrixPrimeSumDef a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        zmodZmodDef_158 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [matrixPrimeSumDef, zmodZmodDef_158]

omit [NeZero p] in
theorem witt_subspace_eq_of_matrix_lem_132 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : WittSubspaceNs46 p)
    (w : Matrix Unit A (WittSubspaceNs46 p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    matrixZmodDef_6 y * (matrixPrimeSumDef a b).map (Int.cast : ℤ → WittSubspaceNs46 p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, matrixZmodDef_6, matrixPrimeSumDef, hab, ha]
  · by_cases abs_eq_lem_1206 : k = b
    · subst abs_eq_lem_1206
      simp [Matrix.mul_apply, matrixZmodDef_6, matrixPrimeSumDef, hka, hb]
    · simp [Matrix.mul_apply, matrixZmodDef_6, matrixPrimeSumDef, hka, abs_eq_lem_1206, h0 k hka abs_eq_lem_1206]

omit [NeZero p] in
theorem witt_subspace_eq_lem_660 (y : WittSubspaceNs46 p) : IsFrame (matrixZmodDef_6 y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [matrixZmodDef_6] using congrFun h0 false

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_zmod_lem_26 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → towerBound → ZMod (p ^ n)}
    (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : MatrixLinearNs1134 fun ω β =>
             zmodZmodDef_158 (Z a) (Z b) 0 β ω := by
  have h := IsConvexMeasureExistsPred82.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [zmodZmodDef_158]

def IsPrimeZmodZmodLePred (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem witt_subspace_lt_of_zmod_lem {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have core_arithmetic_eq_lem_15176 : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ core_arithmetic_eq_lem_15176
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem witt_subspace_eq_of_zmod_lem_14 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (IsPrimeZmodZmodLePred o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [IsPrimeZmodZmodLePred, ZMod.val_natCast, Nat.mod_eq_of_lt (witt_subspace_lt_of_zmod_lem h x v)]

theorem zmod_eq_of_bij_lem_18 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun convexMeasureDef_152 : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        IsPrimeZmodZmodLePred o m convexMeasureDef_152.1 convexMeasureDef_152.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [witt_subspace_eq_of_zmod_lem_14 h] at e'
    have pos : 0 < p ^ (o + 1) := pow_pos (Fact.out : p.Prime).pos _
    have h1 : a.1.val = b.1.val := by
      have := congrArg (· % p ^ (o + 1)) e'
      simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ZMod.val_lt _)] using this
    have h2 : a.2.val = b.2.val := by
      rw [h1] at e'
      exact Nat.eq_of_mul_eq_mul_left pos (by omega)
    exact Prod.ext (ZMod.val_injective _ h1) (ZMod.val_injective _ h2)
  · rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card, ← pow_add]
    congr 1
    omega

omit [NeZero p] in
theorem witt_subspace_eq_of_zmod_lem_10 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    MatrixLinearNs370.zmodZmodDef p (o + 1) (IsPrimeZmodZmodLePred o m x v) = x := by
  rw [MatrixLinearNs370.zmodZmodDef, witt_subspace_eq_of_zmod_lem_14 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def IsPrimeZmodLePred (p o m : ℕ) : towerBound → ZMod (p ^ (m + 1)) := fun ω =>
  IsPrimeZmodZmodLePred o m (MatrixLinearNs370.artinGaloisDef_50 (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (MatrixLinearNs370.artinGaloisDef_50 (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem witt_subspace_prop_lem_452 (o m : ℕ) :
    DependsOn (IsPrimeZmodLePred p o m) (({MatrixLinearNs370.val_iff_lem_8 (p ^ (o + 1)) 0, MatrixLinearNs370.val_iff_lem_8 (p ^ (m + 1)) 2} :
        Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun x y e => by
    simp only [IsPrimeZmodLePred, MatrixLinearNs370.artinGaloisDef_50]
    rw [e _ (by simp), e _ (by simp)]

theorem core_arithmetic_exists_lem_612 (q l : ℕ) :
    DependsOn (MatrixLinearNs370.artinGaloisDef_50 q l) (({MatrixLinearNs370.val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) :=
  fun x y e => by
    simp only [MatrixLinearNs370.artinGaloisDef_50]
    rw [e _ (by simp)]

theorem disjoint_zmod_eq_lem_2 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({MatrixLinearNs370.val_iff_lem_8 q l} : Finset CombinatoricsGraphNs16) {MatrixLinearNs370.val_iff_lem_8 q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem witt_subspace_eq_lem_1234 {o m : ℕ} (h : o ≤ m) :
    MatrixLinearNs1134 fun ω b => zmodZmodDef_158 (IsPrimeZmodLePred p o m) (MatrixLinearNs370.artinGaloisDef_50 (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have IsSubmoduleAbsExistsPred82 : ∀ k l : ℕ, MatrixLinearNs1134 (MatrixLinearNs370.artinGaloisDef_50 (p ^ (k + 1)) l) := fun k l =>
    (MatrixLinearNs370.convex_measure_iff_lem_316.1 (MatrixLinearNs370.convex_measure_eq_lem_5760 (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have h_ne_hyp_266 : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 (p ^ (o + 1)) 0)
      (MatrixLinearNs370.artinGaloisDef_50 (p ^ (m + 1)) 2)) :=
    MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨IsSubmoduleAbsExistsPred82 o 0, IsSubmoduleAbsExistsPred82 m 2,
      MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2 (core_arithmetic_exists_lem_612 _ _) (core_arithmetic_exists_lem_612 _ _)
          (disjoint_zmod_eq_lem_2 (by decide))⟩
  have core_arithmetic_eq_lem_7230 : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (MatrixLinearNs370.artinGaloisDef_50 (p ^ (o + 1)) 0)
      (MatrixLinearNs370.artinGaloisDef_50 (p ^ (m + 1)) 2))
      (MatrixLinearNs370.artinGaloisDef_50 (p ^ (m + 1)) 1)) :=
    MatrixLinearNs370.convex_measure_iff_lem_102.2 ⟨h_ne_hyp_266, IsSubmoduleAbsExistsPred82 m 1, MatrixLinearNs370.convex_measure_prop_of_disjoint_lem_2
      (MatrixLinearNs370.CombinatoricsGraphNs104.convex_measure_prop_lem_56 (core_arithmetic_exists_lem_612 _ _) (core_arithmetic_exists_lem_612 _ _))
          (core_arithmetic_exists_lem_612 _ _)
      (Finset.disjoint_union_left.2 ⟨disjoint_zmod_eq_lem_2 (by decide), disjoint_zmod_eq_lem_2 (by decide)⟩)⟩
  have hd : p ^ (m - o) ∣ p ^ (m + 1) := pow_dvd_pow p (by omega)
  let φ : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m + 1))) × ZMod (p ^ (m + 1)) →+
      (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) :=
    ((AddMonoidHom.id _).prodMap (ZMod.castHom hd (ZMod (p ^ (m - o)))).toAddMonoidHom).prodMap
        (AddMonoidHom.id _)
  have hφ : Function.Surjective φ := by
    rintro ⟨⟨x, v⟩, w⟩
    obtain ⟨u, rfl⟩ := ZMod.castHom_surjective hd v
    exact ⟨((x, u), w), rfl⟩
  let e : (ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o))) × ZMod (p ^ (m + 1)) ≃
      (Bool → ZMod (p ^ (m + 1))) :=
    ((Equiv.ofBijective _ (zmod_eq_of_bij_lem_18 h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (core_arithmetic_eq_lem_7230.comp (MatrixLinearNs370.convex_measure_prop_of_surj_lem_8 φ hφ)).comp (MatrixLinearNs370.convex_measure_eq_lem_4216 e)
  convert hu using 1
  funext ω b
  cases b <;> simp [zmodZmodDef_158, IsPrimeZmodLePred, φ, e]

end WittSubspaceNs1150

open WittSubspaceNs1150 in
theorem witt_subspace_eq_lem_1932 : WittSubspaceNs1150 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ val_fld_48 hξ h_step_hyp_30254 A _ _ Z w IsConvexMeasureExistsPred82 _ h_not_hyp_146
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := h_not_hyp_146
  set y := (p : WittSubspaceNs46 p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have prop_fld_1984 := witt_subspace_eq_of_matrix_lem_132 hab y w ha hb h0
  have hV : MatrixLinearNs1134 fun ω β => zmodZmodDef_158 (Z a) (Z b) 0 β ω := witt_subspace_eq_of_zmod_lem_26 IsConvexMeasureExistsPred82 hab
  have h_step_hyp_32580 : MatrixLinearNs1134 fun ω α => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω) :=
      core_arithmetic_eq_of_zmod_lem_28 IsConvexMeasureExistsPred82 (k := fun _ => o + 1) fun _ => hm
  have hVr : MatrixLinearNs1134 fun ω β => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 (Z a) (Z b) 0 β ω) :=
    core_arithmetic_eq_of_zmod_lem_28 hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (zmodZmodDef_158 (Z a) (Z b) 0) (matrixZmodDef_6 y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (matrixPrimeSumDef a b) (matrixZmodDef_6 y) (Pi.single ((), ⟨o, ho⟩) 1) IsConvexMeasureExistsPred82
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (sum_zmod_eq_lem_14 Z a b) β) ω)
          (witt_subspace_eq_lem_660 y)
    rw [sum_zmod_eq_lem_14, prop_fld_1984] at e
    exact e.symm
  have e2 : val_fld_48 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      val_fld_48 (fun β ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 (Z a) (Z b) 0 β ω)) (matrixZmodDef_6 y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : zmodZmodDef_158 (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z a ω))
        (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z b ω)) 0 =
        fun β ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [zmodZmodDef_158]
    have e := h_step_hyp_30254.2.pull (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) (matrixPrimeSumDef a b) (matrixZmodDef_6 y)
      (Pi.single ((), Fin.last o) 1) h_step_hyp_32580
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (sum_zmod_eq_lem_14 (fun α ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (witt_subspace_eq_lem_660 y)
    rw [sum_zmod_eq_lem_14, prop_fld_1984, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have linear_recurrence_eq_lem_96 : polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) = MatrixLinearNs370.artinGaloisDef_50 (p ^ (o + 1)) 0 := MatrixLinearNs370.matrix_linear_eq_lem_716 ι 0
  have f1 : polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m) = MatrixLinearNs370.artinGaloisDef_50 (p ^ (m + 1)) 1 := MatrixLinearNs370.matrix_linear_eq_lem_716 ι 1
  have H2 : MatrixLinearNs1134 fun ω β => zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 β ω := by
    rw [f1]
    exact witt_subspace_eq_lem_1234 hom
  obtain ⟨g, hg⟩ := MatrixLinearNs370.conj' H2.1 hV.1 (MatrixLinearNs370.CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 H2 hV)
  have back : ∀ β ω, zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 β (g.1.symm ω) =
      zmodZmodDef_158 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (IsPrimeZmodLePred p o m ω)) = polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p o) := by
    funext ω
    rw [linear_recurrence_eq_lem_96]
    exact witt_subspace_eq_of_zmod_lem_10 hom _ _
  have h_exists_hyp_424 : ∃ I : Finset CombinatoricsGraphNs16, IsCoreArithmeticIffPred60 p m ι 1 ∉ I ∧ DependsOn (IsPrimeZmodLePred p o m) (I : Set CombinatoricsGraphNs16) :=
    by
    refine ⟨_, fun hmem => ?_, witt_subspace_prop_lem_452 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have h_step_hyp_51488 : MatrixLinearNs1134 fun ω β => MatrixLinearNs370.zmodZmodDef p (o + 1)
      (zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 β ω) :=
    core_arithmetic_eq_of_zmod_lem_28 H2 (k := fun _ => o + 1) fun _ => hm
  have witt_subspace_eq_lem_336 := hξ.2.zmod_eq_lem_226 (zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0) (matrixZmodDef_6 y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (witt_subspace_eq_lem_660 y)
  have core_arithmetic_exists_lem_182 := h_step_hyp_30254.2.zmod_eq_lem_226 (fun β ω => MatrixLinearNs370.zmodZmodDef p (o + 1)
      (zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 β ω))
    (matrixZmodDef_6 y) (Pi.single ((), Fin.last o) 1) g h_step_hyp_51488 (witt_subspace_eq_lem_660 y)
  have v1 : (fun β => convex_measure_eq_lem_1760 g (zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 β)) =
      zmodZmodDef_158 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => convex_measure_eq_lem_1760 g fun ω => MatrixLinearNs370.zmodZmodDef p (o + 1)
      (zmodZmodDef_158 (IsPrimeZmodLePred p o m) (polynomial_rings_iff_lem_218 ι (convexMeasureDef_40 1 : IsSubmoduleIffPred42 p m)) 0 β ω)) =
      fun β ω => MatrixLinearNs370.zmodZmodDef p (o + 1) (zmodZmodDef_158 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (MatrixLinearNs370.zmodZmodDef p (o + 1)) (back β ω)
  rw [v1] at witt_subspace_eq_lem_336
  rw [v2] at core_arithmetic_exists_lem_182
  refine (core_arithmetic_exists_lem_182.symm.trans ?_).trans witt_subspace_eq_lem_336
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ val_fld_48 ι
      (IsPrimeZmodLePred p o m) c t hξ h_step_hyp_30254 H1 h_exists_hyp_424 H2)

end Arithmetic2.AllDegreesForm.WittSubspaceNs702
