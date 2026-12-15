import Proofs.LinearRecurrence.ArtinGaloisNs50LinearRecurrence2

namespace CoreArithmeticNs2522.ArtinGaloisNs50

open CoreArithmeticNs1168.K Matrix SchemesCurvesGaloisNs4 LinearRecurrenceNs142.LinearRecurrenceNatNs8 IntermediateField

noncomputable def matrixLinearDef_288 (g k m : ℕ) (C : List ℕ) (W : List (List AlgebraicNumbers)) (ν : List AlgebraicNumbers) (V : List (List AlgebraicNumbers))
    (O : List AlgebraicNumbers) (F : List (List AlgebraicNumbers)) : ArtinGaloisNs2698 g k m where
  classes := {a | (linearRecurrenceDef_2 g k a : ℕ) ∈ C}
  table l := core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 _ _) (W.getD (linearRecurrenceDef_2 _ _ l) [])
  matrixMatrixDef_44 := core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 g 8) ν
  value i := core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 _ _) (V.getD i [])
  origin i := O.getD i 0
  forms := F.map (core_arithmetic_eq_lem_110 finFunctionFinEquiv)

variable {α : Type} [Primcodable α] {g k m n r s d : α → ℕ}

theorem computable_eq_lem_946 (hg : Computable g) (hk : Computable k) :
    Computable fun a => wittSubspaceDef_174 (g a) (16 * k a) :=
  (mul (add hg (const 1)) (pow (mul (add hg (const 1)) (pow (mul (const 16) hk) (const 2))) hg)).of_eq fun _ =>
    (wittSubspaceDef_174.eq_1 ..).symm

theorem computable_eq_lem_666 (hg : Computable g) (hk : Computable k) : Computable fun a => artinGaloisDef_112 (g a) (k a) :=
  (mul (mul (const 16) hk) (computable_eq_lem_946 hg hk)).of_eq fun _ => (artinGaloisDef_112.eq_1 ..).symm

theorem computable_eq_lem_394 {x y c : α → ℕ} (hg : Computable g) (hr : Computable r) (hs : Computable s)
    (hx : Computable x) (hy : Computable y) (hc : Computable c) :
    ComputablePred fun a => lift (g a) (r a) (x a) = c a • lift (g a) (s a) (y a) :=
  (computable_exists_lem_14 hg hr hs hx hy hc (const 0)).of_eq fun _ => by simp only [zero_smul, add_zero, exists_const]

theorem computable_eq_zero_lem_10 {x : α → ℕ} (hg : Computable g) (hr : Computable r) (hx : Computable x) :
    ComputablePred fun a => lift (g a) (r a) (x a) = 0 :=
  (computable_eq_lem_394 hg hr hr hx hx (const 0)).of_eq fun _ => by rw [zero_smul]

variable [Primcodable AlgebraicNumbers] [ComputableTypeclass] (D : ComputableStruct4) {C : α → List ℕ} {W V F : α → List (List AlgebraicNumbers)} {ν O : α → List AlgebraicNumbers}
  (hg : Computable g) (hk : Computable k) (hm : Computable m) (hn : Computable n) (hr : Computable r)
  (hs : Computable s) (hd : Computable d) (hC : Computable C) (hW : Computable W) (hV : Computable V)
  (hF : Computable F) (hν : Computable ν) (hO : Computable O)

omit [ComputableTypeclass] in
include D hs hW hV in
theorem submodule_computable_abs_mem_lem {ι : α → Type} (e : ∀ a, ι a ≃ Fin (s a)) : ComputablePred fun a =>
    Submodule.span AlgebraicNumbers (core_arithmetic_eq_lem_110 (e a) '' {u | u ∈ V a}) = Submodule.span AlgebraicNumbers (core_arithmetic_eq_lem_110 (e a) '' {u | u ∈ W a}) := by
  have k {V W : α → List (List AlgebraicNumbers)} (hV : Computable V) (hW : Computable W) := computable_mem_lem_4
    (r := fun a u => core_arithmetic_eq_lem_110 (e a) u ∈ Submodule.span AlgebraicNumbers (core_arithmetic_eq_lem_110 (e a) '' {u | u ∈ W a}))
    ((computable_eq_lem_722 D.span (mvpoly_poly_eq_lem_28 (hs.comp .fst) (mvpoly_poly_eq_lem_28 .snd (hW.comp .fst)))).of_eq fun x => (submodule_abs_exists_lem_50 (e x.1)).symm) hV
  exact (computable_eq_lem_1214 (k hV hW) (k hW hV)).of_eq fun a => by
    simp only [le_antisymm_iff, Submodule.span_le, Set.image_subset_iff]
    rfl

omit [ComputableTypeclass] in
include D hg hk hm hr hs hC hW hV in
theorem submodule_computable_abs_mem_lem_2 : ComputablePred fun a =>
    Submodule.span AlgebraicNumbers (Set.range fun i : Fin (m a) => core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD i [])) =
      Submodule.span AlgebraicNumbers ((fun b l => core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (r a)) ((W a).getD (linearRecurrenceDef_2 _ _ l) []) b) ''
        {b | ∀ z, (linearRecurrenceDef_2 (g a) (k a) z : ℕ) ∈ C a →
          (k a : ℤ) ∣ (PolynomialRingsNs1402.up b).1 ⬝ᵥ (PolynomialRingsNs1402.up z).2 - (PolynomialRingsNs1402.up b).2 ⬝ᵥ (PolynomialRingsNs1402.up z).1}) := by
  classical
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_eq_lem_10 .fst
  have p := computable_mem_lem_2 (computable_iff_lem_10 (computable_mem_lem .snd (hC.comp π)) (computable_dvd_lem (natCast (hk.comp π))
    (computable_eq_lem_1246 (hg.comp π) (hr.comp π) (hk.comp π) (snd .fst) .snd))) ((computable_eq_lem_194 hg hk).comp .fst)
  have c := map ((computable_eq_lem_194 hg hs).comp .fst) (h := fun (x : α × ℕ) l => ((W x.1).getD l []).getD x.2 0)
    (by fun_prop)
  refine (submodule_computable_abs_mem_lem D (mul (pow hs hg) (pow hs hg)) (computable_eq_lem_996 (computable_eq_lem_272 (computable_eq_lem_194 hg hr) p) c)
    (computable_eq_lem_996 (computable_eq_lem_14 hm) (computable_eq_lem_20 (hV.comp .fst) .snd (const [])))
      fun a => linearRecurrenceDef_2 (g a) (s a)).of_eq fun a => Eq.congr (congrArg _ ?_) (congrArg _ ?_)
  · simp [Set.ext_iff, Fin.exists_iff]
  · ext u
    simp only [Set.mem_image, Set.mem_ofPred_eq, List.mem_map, List.mem_filter, exists_exists_and_eq_and, and_assoc,
      decide_eq_true_eq, ← linear_recurrence_iff_lem_8 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154,
      funext_iff, core_arithmetic_eq_lem_110, linear_recurrence_exists_lem_70]

include D hg hm hs hd hV hF in
theorem abs_iff_of_computable_lem : ComputablePred fun a => ∀ v : (Fin (d a) → Fin (m a)) → AlgebraicNumbers,
    (∀ l, ∑ μ, v μ * ∏ j, core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD (μ j) []) l = 0) ↔
      v ∈ Submodule.span AlgebraicNumbers {Q | Q ∈ (F a).map (core_arithmetic_eq_lem_110 finFunctionFinEquiv)} := by
  have c : Computable fun x : (α × ℕ) × ℕ =>
    ((List.range (d x.1.1)).map fun j => ((V x.1.1).getD (IsCombinatoricsGraphIffPred (m x.1.1) x.2 j) []).getD x.1.2 0).prod := by fun_prop
  have L := computable_eq_lem_996 (computable_eq_lem_194 hg hs) (computable_eq_lem_996 (computable_eq_lem_14 ((pow hm hd).comp .fst)) c)
  refine (computable_eq_lem_722 D.kernel (mvpoly_poly_eq_lem_28 (pow hm hd) (mvpoly_poly_eq_lem_28 L hF))).of_eq fun a => (submodule_iff_lem_96 finFunctionFinEquiv).symm.trans
    (forall_congr' fun v => iff_congr ?_ (by simp only [List.mem_map]; rfl))
  have p : ∀ f : ℕ → AlgebraicNumbers, ((List.range (d a)).map f).prod = ∏ j : Fin (d a), f j := fun f => Finset.prod_range f
  simp only [List.forall_mem_map, ← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), dotProduct, core_arithmetic_eq_lem_110, linear_recurrence_exists_lem_70, p,
    linear_recurrence_eq_lem_64]

omit [ComputableTypeclass] in
include hg hk hm hr hs hW hV hν hO in
theorem computable_eq_zero_lem_4 : ComputablePred fun a => ∀ l, PolynomialRingsNs1402.up l = 0 →
    (∀ i : Fin (m a), core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD i []) l = (O a).getD i 0) ∧
      ∀ b b', PolynomialRingsNs1402.up b' = k a • PolynomialRingsNs1402.up b → core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (r a)) ((W a).getD (linearRecurrenceDef_2 _ _ l) []) b' =
        core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) 8) (ν a) b := by
  have π : Computable fun x : ((α × ℕ) × ℕ) × ℕ => x.1.1.1 := computable_eq_lem_10 (computable_eq_lem_10 .fst)
  have p := computable_iff_lem_10 (computable_eq_lem_394 (hg.comp π) (hr.comp π) (const 8) .snd (snd .fst) (hk.comp π))
    (computable_eq_lem_590 (computable_eq_lem_20 (computable_eq_lem_20 (hW.comp π) (snd (computable_eq_lem_10 .fst)) (const [])) .snd (const 0)) (computable_eq_lem_20 (hν.comp π) (snd .fst) (const 0)))
  have q := computable_mem_lem_4 (r := fun (x : α × ℕ) i => ((V x.1).getD i []).getD x.2 0 = (O x.1).getD i 0)
    (computable_eq_lem_590 (by fun_prop) (by fun_prop)) (computable_eq_lem_14 (hm.comp .fst))
  refine (computable_mem_lem_2 (computable_iff_lem_10 (computable_eq_zero_lem_10 (hg.comp .fst) (hs.comp .fst) .snd) (computable_eq_lem_1214 q
    (computable_mem_lem_2 (computable_mem_lem_2 p ((computable_eq_lem_194 hg hr).comp (computable_eq_lem_10 .fst)))
      ((computable_eq_lem_194 hg (const 8)).comp .fst)))) (computable_eq_lem_194 hg hs)).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_36 (Equiv.refl (Fin (m a))), ← linear_recurrence_eq_lem_154,
    core_arithmetic_eq_lem_110, Equiv.refl_apply]

omit [ComputableTypeclass] in
include D hg hn hν in
theorem computable_eq_lem_186 : ComputablePred fun a => IsAbsExistsPred264 (n a) (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) 8) (ν a)) := by
  classical
  have c := computable_eq_lem_194 hg (const 8)
  have p := computable_exists_lem_14 (hg.comp (computable_eq_lem_10 (Computable.fst (α := α × ℕ)))) (const 8) (const 8) .snd (snd .fst)
    (const 1) (const 2)
  have L := computable_eq_lem_996 (computable_eq_lem_272 (c.comp .fst) p) (computable_eq_lem_20 (hν.comp (computable_eq_lem_10 .fst)) .snd (const 0))
  have q := computable_eq_lem_722 D.schemes_curves_exists_lem_30
    (mvpoly_poly_eq_lem_28 (hn.comp (computable_eq_lem_10 .fst)) (mvpoly_poly_eq_lem_28 (computable_eq_lem_20 (hν.comp (computable_eq_lem_10 .fst)) .snd (const 0)) (L.comp .fst)))
  refine (computable_mem_lem_2 (computable_mem_lem_2 q (c.comp .fst)) c).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_8 (linearRecurrenceDef_2 _ _), ← linear_recurrence_eq_lem_154, one_smul,
    List.mem_map, List.mem_filter, and_assoc, decide_eq_true_eq]
  exact forall_comm

include D hg hk hm hn hr hs hC hV in
theorem artin_galois_eq_of_computable_lem_10 : ComputablePred fun a => ∀ l z, (linearRecurrenceDef_2 (g a) (k a) z : ℕ) ∈ C a →
    ∀ t : (Fin (g a) → ℤ) × (Fin (g a) → ℤ), PolynomialRingsNs1402.up l = r a • (PolynomialRingsNs1402.up z + k a • t) →
      ∀ i j : Fin (m a), IsPrimeLtPred12 (n a)
      (core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD i []) l / core_arithmetic_eq_lem_110 (linearRecurrenceDef_2 (g a) (s a)) ((V a).getD j []) l) := by
  have π : Computable fun x : (α × ℕ) × ℕ => x.1.1 := computable_eq_lem_10 .fst
  have u := computable_eq_lem_722 D.discr_log_prime_le_lem (g := fun x : ((α × ℕ) × ℕ) × ℕ => (n x.1.1.1,
    ((V x.1.1.1).getD x.1.2 []).getD x.1.1.2 0 / ((V x.1.1.1).getD x.2 []).getD x.1.1.2 0)) (by fun_prop)
  have q := computable_mem_lem_2 (computable_mem_lem_2 u (computable_eq_lem_14 (hm.comp π))) (computable_eq_lem_14 (hm.comp .fst))
  refine (computable_mem_lem_2 (computable_mem_lem_2 (computable_iff_lem_10 (computable_mem_lem .snd (hC.comp π)) (computable_iff_lem_10
    (computable_exists_lem_14 (hg.comp π) (hs.comp π) (hk.comp π) (snd .fst) .snd (hr.comp π) (hk.comp π))
      (computable_eq_lem_722 q .fst))) ((computable_eq_lem_194 hg hk).comp .fst)) (computable_eq_lem_194 hg hs)).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_36 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_36 (Equiv.refl (Fin (m a))), ← linear_recurrence_eq_lem_154,
    core_arithmetic_eq_lem_110, Equiv.refl_apply, forall_exists_index]

include D hg hk hm hn hC hW hV hF hν hO in
theorem computable_eq_lem_408 {β : α → AlgebraicNumbers} (hβ : Computable β) : ComputablePred fun a =>
    (matrixLinearDef_288 (g a) (k a) (m a) (C a) (W a) (ν a) (V a) (O a) (F a)).CoreArithmeticModelNs ℚ⟮β a⟯ (n a) := by
  have N := mul (const 16) hk
  have T := mul N (computable_eq_lem_666 hg hk)
  have μ {l : α × ℕ → AlgebraicNumbers} (hl : Computable l) := computable_eq_lem_722 D.convexMeasureDef_638 (mvpoly_poly_eq_lem_28 (hβ.comp .fst) hl)
  have z := computable_exists_lem_16 (r := fun a z => z ∈ C a ∧ lift (g a) (k a) z = 0) (computable_eq_lem_1214 (computable_mem_lem .snd (hC.comp .fst))
    (computable_eq_zero_lem_10 (hg.comp .fst) (hk.comp .fst) .snd)) (computable_eq_lem_194 hg hk)
  have o := computable_mem_lem_2 (μ (computable_eq_lem_20 (hO.comp .fst) .snd (const 0))) (computable_eq_lem_14 hm)
  have f := computable_mem_lem_2 (computable_mem_lem_2 (computable_eq_lem_722 D.convexMeasureDef_638 (mvpoly_poly_eq_lem_28 (hβ.comp (computable_eq_lem_10 .fst))
    (computable_eq_lem_20 (snd .fst) .snd (const 0)))) (computable_eq_lem_14 ((pow hm (computable_eq_lem_946 hg hk)).comp .fst))) hF
  refine (computable_eq_lem_1214 (computable_eq_lem_1214 z (computable_eq_lem_722 D.table (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 hg (mvpoly_poly_eq_lem_28 N (computable_eq_lem_666 hg hk))) hW))) (computable_eq_lem_1214 (computable_eq_lem_1214
    (submodule_computable_abs_mem_lem_2 D hg hk hm N T hC hW hV) (abs_iff_of_computable_lem D hg hm T (computable_eq_lem_946 hg hk) hV hF))
      (computable_eq_lem_1214 (computable_eq_lem_1214 o f) (computable_eq_lem_1214 (computable_eq_zero_lem_4 hg (mul (const 2) hk) hm N T hW hV hν hO) (computable_eq_lem_1214
        (computable_eq_lem_186 D hg hn hν) (artin_galois_eq_of_computable_lem_10 D hg hk hm hn
          (mul (const 4) (computable_eq_lem_666 hg hk)) T hC hV)))))).of_eq fun a => ?_
  simp only [← linear_recurrence_iff_lem_8 (linearRecurrenceDef_2 _ _), ← linear_recurrence_iff_lem_36 finFunctionFinEquiv,
    ← linear_recurrence_iff_lem_36 (Equiv.refl (Fin (m a))), ← linear_recurrence_eq_lem_154]
  exact ⟨fun ⟨⟨p₁, p₂, _, _, p₃⟩, ⟨p₄, p₅⟩, ⟨p₆, h_step_hyp_340⟩, h_step_hyp_24554, p⟩ => ⟨fun e => p₂ (by simp [artinGaloisDef_112, e]), p₁, p₃, p₄, p₅,
    ⟨p₆, List.forall_mem_map.2 h_step_hyp_340⟩, h_step_hyp_24554, p.1, p.2⟩, fun h => ⟨⟨h.zero_mem,
      by simp [artinGaloisDef_112, wittSubspaceDef_174, h.ne_zero], by omega, dvd_mul_right _ _, h.core_arithmetic_prop_of_inj_lem_36⟩,
        ⟨h.matrix_linear_eq_zero_of_matrix_sum_lem, h.kernel⟩, ⟨h.nat_deg_ne_zero_of_coeff_lem.1, List.forall_mem_map.1 h.nat_deg_ne_zero_of_coeff_lem.2⟩,
        h.zero, h.core_arithmetic_eq_of_log_prime_lem, h.discr_log_prime_le_lem⟩⟩

end CoreArithmeticNs2522.ArtinGaloisNs50
