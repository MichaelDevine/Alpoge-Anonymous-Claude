module

public import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

open Filter Topology
noncomputable section
namespace PlacedTensorLiouville.ConvexMeasureNs2020
universe u
open CoreArithmeticNs170 CoreArithmeticNs170.Sub ConvexMeasureNs826

section Elements
variable {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_2282 (f : M.matrixLinearDef_1282) {A B : M.Sub ι} (h : A ≤ B) : A.matrixLinearDef_58 f ≤ B.matrixLinearDef_58 f :=
  (CoreArithmeticNs170.Sub.submodule_eq_lem_330 f).monotone_l h

theorem core_arithmetic_le_lem_4740 (f : M.matrixLinearDef_1282) (A : M.Sub ι) : A.matrixLinearDef_58 (-f) = A.matrixLinearDef_58 f := by
  refine CoreArithmeticNs170.Sub.ext fun y => ?_
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84]
  constructor <;> rintro ⟨x, hx, rfl⟩ <;> exact ⟨-x, A.1.neg_mem hx, by funext i; simp⟩

theorem core_arithmetic_iff_lem_656 (f g : M.matrixLinearDef_1282) :
    (⊤ : M.Sub ι).matrixLinearDef_58 (f * g) ≤ (⊤ : M.Sub ι).matrixLinearDef_58 f :=
  (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_2128 f g ⊤).trans_le (core_arithmetic_le_lem_2282 f le_top)

theorem core_arithmetic_iff_lem_976 {f : M.matrixLinearDef_1282} : (⊤ : M.Sub Unit).matrixLinearDef_58 f = ⊥ ↔ f = 0 := by
  refine ⟨fun h => Subtype.ext (LinearMap.ext fun w => ?_), fun h => h ▸ CoreArithmeticNs170.Sub.matrix_linear_le_lem_1668 _⟩
  have hw :=
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 h.le _ (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨fun _ : Unit => w, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, rfl⟩)
  exact congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 hw) ()

theorem core_arithmetic_mem_lem_770 (f : M.matrixLinearDef_1282) :
    (⊤ : M.Sub ι).matrixLinearDef_58 f = ((⊤ : M.Sub Unit).matrixLinearDef_58 f).pow ι := by
  simpa using CoreArithmeticNs170.Sub.matrix_eq_lem_1242 (ι := ι) f ⊤

theorem core_arithmetic_eq_lem_3068 {e : M.matrixLinearDef_1282} (he : e * e = e) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).matrixLinearDef_58 e).1) (i : ι) : e.1 (x i) = x i := by
  obtain ⟨y, -, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val he) (y i)

theorem core_arithmetic_eq_zero_lem_524 {e e' : M.matrixLinearDef_1282} (h : e * e' = 0) {x : ι → M.W}
    (hx : x ∈ ((⊤ : M.Sub ι).matrixLinearDef_58 e').1) (i : ι) : e.1 (x i) = 0 := by
  obtain ⟨y, -, rfl⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.1 hx
  exact LinearMap.congr_fun (congrArg Subtype.val h) (y i)

theorem core_arithmetic_eq_lem_17122 {e e' : M.matrixLinearDef_1282} (he : e * e = e) (matrix_linear_eq_zero_lem_1192 : e' * e' = e') (h : e * e' = 0)
    (h' : e' * e = 0) :
    (⊤ : M.Sub ι).matrixLinearDef_58 (e + e') = (⊤ : M.Sub ι).matrixLinearDef_58 e ⊔ (⊤ : M.Sub ι).matrixLinearDef_58 e' ∧
      (⊤ : M.Sub ι).matrixLinearDef_58 e ⊓ (⊤ : M.Sub ι).matrixLinearDef_58 e' = ⊥ := by
  refine ⟨le_antisymm (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 _ _ _) (sup_le ?_ ?_), eq_bot_iff.2 ?_⟩ <;>
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x hx => ?_
  · exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨x, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, funext fun i => by
      simp [core_arithmetic_eq_lem_3068 he hx, core_arithmetic_eq_zero_lem_524 h' hx]⟩
  · exact CoreArithmeticNs170.Sub.matrix_linear_iff_lem_84.2 ⟨x, CoreArithmeticNs170.Sub.submodule_iff_lem_4 _, funext fun i => by
      simp [core_arithmetic_eq_lem_3068 matrix_linear_eq_zero_lem_1192 hx, core_arithmetic_eq_zero_lem_524 h hx]⟩
  · rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16] at hx
    exact CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun i =>
      (core_arithmetic_eq_lem_3068 he hx.1 i).symm.trans (core_arithmetic_eq_zero_lem_524 h hx.2 i))

theorem core_arithmetic_eq_of_inj_lem_78 {f : M.matrixLinearDef_1282} (hf : Function.Injective f.1) (A : M.Sub ι) :
    A ⊓ IsMatrixLinearIffPred130 f ⊥ = ⊥ := by
  refine eq_bot_iff.2 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x hx => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun i => hf ?_))
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_148, CoreArithmeticNs170.Sub.submodule_iff_lem_2] at hx
  simpa using congrFun hx.2 i

theorem core_arithmetic_iff_lem_288 (Γ : M.Sub (Unit ⊕ Unit)) (total : ∀ w, ∃ x ∈ Γ.1, x (.inl ()) = w)
    (single : ∀ x ∈ Γ.1, x (.inl ()) = 0 → x (.inr ()) = 0) :
    ∃ f : M.matrixLinearDef_1282, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have uniq : ∀ x ∈ Γ.1, ∀ y ∈ Γ.1, x (.inl ()) = y (.inl ()) → x (.inr ()) = y (.inr ()) :=
    fun x hx y hy hxy => by simpa [sub_eq_zero] using single _ (Γ.1.sub_mem hx hy) (by simp [hxy])
  choose c hc h_step_hyp_22396 using total
  let g : M.W →ₗ[R] M.W :=
    { toFun := fun w => c w (.inr ())
      map_add' := fun a b => by
        simpa using uniq _ (hc (a + b)) _ (Γ.1.add_mem (hc a) (hc b)) (by simp [h_step_hyp_22396])
      map_smul' := fun r a => by
        simpa using uniq _ (hc (r • a)) _ (Γ.1.smul_mem r (hc a)) (by simp [h_step_hyp_22396]) }
  have key : ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = g (x (.inl ())) := fun x =>
    ⟨fun hx => uniq x hx _ (hc _) (h_step_hyp_22396 _).symm, fun hx => by
      convert hc (x (.inl ()))
      ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩)
      exacts [(h_step_hyp_22396 _).symm, hx]⟩
  exact ⟨⟨g, Γ.1, Γ.2, key⟩, key⟩

theorem core_arithmetic_eq_lem_18762 (f : M.matrixLinearDef_1282) : (matrix_linear_prop_lem_2 f).map (IsCoreArithmeticExistsPred526 R Sum.inl) = (⊤ : M.Sub Unit) := by
  refine eq_top_iff.2 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun y _ =>
    CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.2 ⟨Sum.elim y fun _ => f.1 (y ()), CoreArithmeticNs170.matrix_linear_iff_lem_18.2 rfl, rfl⟩)

theorem core_arithmetic_eq_lem_23844 (f g : M.matrixLinearDef_1282) :
    (matrix_linear_prop_lem_2 f ⊓ matrix_linear_prop_lem_2 g).map (IsCoreArithmeticExistsPred526 R Sum.inl) = (⊥ : M.Sub Unit).IsMatrixLinearIffPred130 (f - g) := by
  refine CoreArithmeticNs170.Sub.ext fun y => ?_
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_148, CoreArithmeticNs170.Sub.submodule_iff_lem_2]
  simp only [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.matrix_linear_iff_lem_18]
  constructor
  · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
    exact funext fun _ => show f.1 _ - g.1 _ = 0 from sub_eq_zero.2 (h1.symm.trans h2)
  · exact fun hy => ⟨Sum.elim y fun _ => f.1 (y ()), ⟨rfl, sub_eq_zero.1 (congrFun hy ())⟩, rfl⟩
end Elements

section h_step_hyp_42970
variable {R : Type} [CommRing R] {M : ConvexMeasureNs826.{u} R} {ι : Type} [Fintype ι]

theorem core_arithmetic_le_lem_4348 (A B : M.Sub ι) : matrixLinearDef_900 (A ⊔ B) ≤ matrixLinearDef_900 A + matrixLinearDef_900 B := by
  linarith [convex_measure_eq_lem_6674 A B, matrix_le_lem_220 (A ⊓ B)]

theorem core_arithmetic_le_lem_484 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) : matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) ≤ matrixLinearDef_900 S := by
  linarith [convex_measure_eq_lem_1664 f S, matrix_le_lem_220 (S ⊓ CoreArithmeticNs170.Sub.IsMatrixLinearIffPred130 f ⊥)]

theorem core_arithmetic_prop_of_inj_lem_16 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} (hf : Function.Injective f.1) (S : M.Sub ι) :
    matrixLinearDef_900 (M := M) (S.matrixLinearDef_58 f) = matrixLinearDef_900 S := by
  simpa [core_arithmetic_eq_of_inj_lem_78 hf, convex_measure_eq_zero_lem_754] using (convex_measure_eq_lem_1664 f S).symm

theorem core_arithmetic_eq_lem_6532 {f : M.toCoreArithmeticNs170.matrixLinearDef_1282} {G : M.Sub (Unit ⊕ Unit)} (h : G ≤ matrix_linear_prop_lem_2 f) :
    matrixLinearDef_900 (G.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = matrixLinearDef_900 G := by
  have hk : G ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ := by
    refine eq_bot_iff.2 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.2 fun x hx => CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 ?_)
    rw [CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450, CoreArithmeticNs170.Sub.submodule_iff_lem_2] at hx
    have h0 : x (.inl ()) = 0 := congrFun hx.2 ()
    have h1 := CoreArithmeticNs170.matrix_linear_iff_lem_18.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 h _ hx.1)
    ext (⟨⟨⟩⟩ | ⟨⟨⟩⟩) <;> simp [h1, h0]
  rw [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R Sum.inl) G, hk, convex_measure_eq_zero_lem_754, add_zero]

theorem core_arithmetic_eq_lem_23932 (f : M.toCoreArithmeticNs170.matrixLinearDef_1282) : matrixLinearDef_900 (M := M) (matrix_linear_prop_lem_2 f) = M.mass_2 := by
  rw [← core_arithmetic_eq_lem_6532 (le_refl (matrix_linear_prop_lem_2 f)), core_arithmetic_eq_lem_18762]
  rfl

theorem core_arithmetic_iff_lem_298 (Γ : M.Sub (Unit ⊕ Unit)) (h₁ : matrixLinearDef_900 (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = M.mass_2)
    (h₂ : matrixLinearDef_900 Γ = M.mass_2) : ∃ f : M.toCoreArithmeticNs170.matrixLinearDef_1282, ∀ x, x ∈ Γ.1 ↔ x (.inr ()) = f.1 (x (.inl ())) := by
  have det_exists_lem_30 : Γ ⊓ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 R Sum.inl) (⊥ : M.Sub Unit) = ⊥ :=
    (core_arithmetic_le_lem_3452 bot_le (by rw [convex_measure_eq_zero_lem_754]; linarith [convex_measure_eq_of_matrix_lem_64 (IsCoreArithmeticExistsPred526 R Sum.inl) Γ])).symm
  refine core_arithmetic_iff_lem_288 (M := M.toCoreArithmeticNs170) Γ (fun w => ?_) (fun x hx h0 => ?_)
  · obtain ⟨x, hx, hxw⟩ := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_948.1 (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1
      (core_arithmetic_le_lem_3452 le_top h₁.ge).ge _ (CoreArithmeticNs170.Sub.submodule_iff_lem_4 fun _ : Unit => w))
    exact ⟨x, hx, congrFun hxw ()⟩
  · have hx' := CoreArithmeticNs170.Sub.matrix_linear_iff_lem_580.1 det_exists_lem_30.le x
      (CoreArithmeticNs170.Sub.matrix_linear_iff_lem_16.2 ⟨hx, CoreArithmeticNs170.Sub.matrix_linear_iff_lem_450.2 (CoreArithmeticNs170.Sub.submodule_iff_lem_2.2 (funext fun _ => h0))⟩)
    exact congrFun (CoreArithmeticNs170.Sub.submodule_iff_lem_2.1 hx') _

theorem core_arithmetic_eq_lem_16164 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) : ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub (Unit ⊕ Unit)) (matrix_linear_prop_lem_2 f) (matrix_linear_prop_lem_2 g) =
    2 * matrixLinearDef_900 ((⊤ : M.Sub Unit).matrixLinearDef_58 (f - g) : M.Sub Unit) := by
  have hA := core_arithmetic_eq_lem_23844 f g ▸ core_arithmetic_eq_lem_6532 (G := matrix_linear_prop_lem_2 f ⊓ matrix_linear_prop_lem_2 g) inf_le_left
  have hk := convex_measure_eq_lem_1664 (f - g) (⊤ : M.Sub Unit)
  rw [top_inf_eq] at hk
  have hm : matrixLinearDef_900 (⊤ : M.Sub Unit) = M.mass_2 := rfl
  rw [ConvexMeasureNs2062.convexMeasureDef_34, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
  linarith [convex_measure_eq_lem_6674 (matrix_linear_prop_lem_2 f) (matrix_linear_prop_lem_2 g), core_arithmetic_eq_lem_23932 f, core_arithmetic_eq_lem_23932 g]

theorem card_le_lem_862 (f g : M.toCoreArithmeticNs170.matrixLinearDef_1282) (S : M.Sub ι) :
    ConvexMeasureNs2062.rel (S.matrixLinearDef_58 f : M.Sub ι) (S.matrixLinearDef_58 g) ≤
    Fintype.card ι * matrixLinearDef_900 ((⊤ : M.Sub Unit).matrixLinearDef_58 (f - g) : M.Sub Unit) := by
  have hAB : (S.matrixLinearDef_58 f : M.Sub ι) ≤ S.matrixLinearDef_58 g ⊔ (⊤ : M.Sub ι).matrixLinearDef_58 (f - g) := by
    simpa using (CoreArithmeticNs170.Sub.submodule_matrix_le_lem_6 g (f - g) S).trans (sup_le_sup_left (core_arithmetic_le_lem_2282 _ le_top) _)
  have hC := card_eq_lem_550 (M := M) (ι := ι) ((⊤ : M.Sub Unit).matrixLinearDef_58 (f - g))
  rw [← core_arithmetic_mem_lem_770] at hC
  rw [ConvexMeasureNs2062.rel, convex_measure_eq_lem_1920, convex_measure_eq_lem_1920]
  linarith [convex_measure_eq_lem_6674 (S.matrixLinearDef_58 f : M.Sub ι) (S.matrixLinearDef_58 g), core_arithmetic_le_lem_1328 (sup_le hAB le_sup_left),
    core_arithmetic_le_lem_4348 (S.matrixLinearDef_58 g : M.Sub ι) ((⊤ : M.Sub ι).matrixLinearDef_58 (f - g))]

theorem tendsto_eq_lem_416 (f : ℕ → M.toCoreArithmeticNs170.matrixLinearDef_1282)
    (h : ∀ ε > 0, ∃ N, ∀ m ≥ N, ∀ n ≥ N, matrixLinearDef_900 (Sub.matrixLinearDef_58 (f m - f n) (⊤ : M.Sub Unit)) < ε) :
    ∃ g : M.toCoreArithmeticNs170.matrixLinearDef_1282,
      Tendsto (fun n => matrixLinearDef_900 (Sub.matrixLinearDef_58 (f n - g) (⊤ : M.Sub Unit))) atTop (𝓝 0) := by
  obtain ⟨Γ, hΓ⟩ := ConvexMeasureNs2062.tendsto_eq_lem_416 (fun n => (matrix_linear_prop_lem_2 (f n) : M.Sub (Unit ⊕ Unit))) fun ε hε => by
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    exact ⟨N, fun m hm n hn => by simp only [core_arithmetic_eq_lem_16164]; linarith [hN m hm n hn]⟩
  have hm : matrixLinearDef_900 (⊤ : M.Sub Unit) = M.mass_2 := rfl
  have hd : ∀ n, |M.mass_2 - matrixLinearDef_900 Γ| ≤ ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub (Unit ⊕ Unit)) (matrix_linear_prop_lem_2 (f n)) Γ :=
    fun n => by simpa [convex_measure_eq_lem_1920, core_arithmetic_eq_lem_23932] using ConvexMeasureNs2062.abs_le_lem_772 (matrix_linear_prop_lem_2 (f n)) Γ
  have hd' : ∀ n, M.mass_2 - matrixLinearDef_900 (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) ≤
      ConvexMeasureNs2062.convexMeasureDef_34 (L := M.Sub (Unit ⊕ Unit)) (matrix_linear_prop_lem_2 (f n)) Γ := fun n => by
    have h1 := matrix_le_lem_242 (IsCoreArithmeticExistsPred526 R Sum.inl) (matrix_linear_prop_lem_2 (f n)) Γ
    rw [core_arithmetic_eq_lem_18762, convex_measure_eq_lem_1834 le_top] at h1
    linarith
  have e₂ : matrixLinearDef_900 Γ = M.mass_2 := by linarith [abs_nonpos_iff.1 (ge_of_tendsto' hΓ hd)]
  have e₁ : matrixLinearDef_900 (Γ.map (IsCoreArithmeticExistsPred526 R Sum.inl) : M.Sub Unit) = M.mass_2 :=
    le_antisymm (core_arithmetic_le_lem_1328 le_top) (by linarith [ge_of_tendsto' hΓ hd'])
  obtain ⟨g, hg⟩ := core_arithmetic_iff_lem_298 Γ e₁ e₂
  have h_step_hyp_2884 : matrix_linear_prop_lem_2 g = Γ := CoreArithmeticNs170.Sub.ext fun x => by rw [CoreArithmeticNs170.matrix_linear_iff_lem_18, hg]
  exact ⟨g, by simpa [← h_step_hyp_2884, core_arithmetic_eq_lem_16164] using hΓ.div_const 2⟩
end h_step_hyp_42970

end PlacedTensorLiouville.ConvexMeasureNs2020
