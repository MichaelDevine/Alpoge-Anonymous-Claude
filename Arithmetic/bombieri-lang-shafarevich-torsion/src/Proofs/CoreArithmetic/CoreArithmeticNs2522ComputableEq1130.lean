import Proofs.CoreArithmetic.CoreArithmeticNs2522CoreArithmetic1352

namespace CoreArithmeticNs2522

open WittSubspaceNs1178 LinearRecurrenceNs142.LinearRecurrenceNatNs8

open private computable_eq_lem_1238 from Proofs.ArtinGalois.CoreArithmeticNs2522ArtinGaloisStruct552

variable {e C : ℕ → ℕ → ℕ} {α : Type} [Primcodable α] {g N d k r : α → ℕ}

theorem computable_eq_lem_1130 (he : Computable₂ e) : Computable₂ fun k n => bound (e k) n := by
  have hs : Computable₂ fun k n => matrix_linear_eq_lem_192 (e k) n := by
    obtain ⟨f, hf, coreArithmeticDef_570⟩ : ∃ f : ℕ × ℕ → ℕ, Computable f ∧ ∀ k n, e k n = f (k, n) := ⟨_, he, fun _ _ => rfl⟩
    simp only [Computable₂, matrix_linear_eq_lem_192, coreArithmeticDef_570]
    fun_prop
  exact iterate (h := fun (x : ℕ × ℕ) n => matrix_linear_eq_lem_192 (e x.1) n) (n := fun x => x.2 + 1) (g := fun x => x.2)
    (hs.comp (Computable.fst.comp .fst) .snd) (Computable.succ.comp .snd) .snd

theorem computable_eq_lem_736 : Computable abelianHeightsDef_184 := computable_eq_lem_1308 (map computable_eq_lem_1242 (computable_eq_lem_26 .snd))

theorem computable_eq_lem_978 : Computable coreArithmeticDef_1352 := by
  unfold coreArithmeticDef_1352
  fun_prop

variable (hg : Computable g) (hN : Computable N)
include hg hN

theorem computable_eq_lem_536 (hk : Computable k) : Computable fun x => IsMvpolyPolyNeZeroPred (g x) (N x) (k x) := by
  unfold IsMvpolyPolyNeZeroPred
  fun_prop

theorem computable_eq_lem_1002 (hk : Computable k) : Computable fun x => core_arithmetic_eq_lem_288 (k x) (g x) (N x) := by
  unfold core_arithmetic_eq_lem_288
  fun_prop

theorem computable_eq_lem_1268 (hd : Computable d) : Computable fun x => coreArithmeticDef_1310 (g x) (N x) (d x) := by
  unfold coreArithmeticDef_1310
  fun_prop

theorem computable_eq_lem_260 (hd : Computable d) : Computable fun x => coreArithmeticDef_2872 (g x) (N x) (d x) := by
  have hk := computable_eq_lem_1060.comp hg hN
  unfold coreArithmeticDef_2872 IsLogHeightNeZeroPred
  exact add (mul hd (add (add (mul (add (computable_eq_lem_1002 hg hN hk) (.const 1)) hk) (.const 1))
    (computable_eq_lem_978.comp hd))) (.const 1)

theorem computable_eq_lem_778 (hr : Computable r) : Computable fun x => wittSubspaceDef_612 (g x) (N x) (r x) := by
  have hk := computable_eq_lem_1060.comp hg hN
  unfold wittSubspaceDef_612
  exact add (add (add (add (computable_eq_lem_1002 hg hN hk) (mul hr (pow hN (mul (.const 2) hg)))) hr) hk) (.const 1)

theorem computable_eq_lem_812 (he : Computable₂ e) (hk : Computable k) (hr : Computable r) :
    Computable fun x => wittSubspaceDef_880 (e (k x)) (g x) (N x) (r x) := by
  have : Computable fun x => (N x ^ (2 * g x) + 1) * wittSubspaceDef_174 (g x) (N x) := by
    unfold wittSubspaceDef_174
    fun_prop
  unfold wittSubspaceDef_880
  exact add ((computable_eq_lem_1130 he).comp hk (computable_eq_lem_778 hg hN hr)) this

theorem computable_eq_lem_530 (hd : Computable d) (hk : Computable k) :
    Computable fun x => coreArithmeticDef_1804 (g x) (N x) (d x) (k x) := by
  have : Computable fun x => 3 ^ (1 + k x * 2 + 4 ^ g x * d x + d x) := by fun_prop
  unfold coreArithmeticDef_1804
  exact add hk (mul (add (.const 1) hk)
    (pow (computable_eq_lem_536 hg hN (add (.const 1) (computable_eq_lem_736.comp this))) (.const 2)))

theorem computable_eq_lem_444 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => coreArithmeticDef_522 e C (g x) (N x) (d x) := by
  refine computable_eq_lem_530 hg hN hd ?_
  obtain ⟨r, hr, coreArithmeticDef_1504⟩ : ∃ r, Computable r ∧ ∀ x, coreArithmeticDef_2872 (g x) (N x) (d x) = r x :=
    ⟨_, computable_eq_lem_260 hg hN hd, fun _ => rfl⟩
  obtain ⟨c, hc, mvpoly_poly_eq_lem_1066⟩ : ∃ c, Computable c ∧ ∀ x, coreArithmeticDef_538 (g x) (N x) = c x :=
    ⟨_, Computable₂.comp (f := coreArithmeticDef_538) (CombinatoricsGraphNs334.computable_eq_lem_1332.comp computable_eq_lem_1238) hg hN,
      fun _ => rfl⟩
  obtain ⟨D, hD, coreArithmeticDef_430⟩ : ∃ D : α × ℕ → ℕ, Computable D ∧ ∀ x j, wittSubspaceDef_880 (e j) (g x) (N x) (r x) = D (x, j) :=
    ⟨_, computable_eq_lem_812 (hg.comp .fst) (hN.comp .fst) he .snd (hr.comp .fst), fun _ _ => rfl⟩
  obtain ⟨T, hT, eT⟩ : ∃ T : α × ℕ → ℕ, Computable T ∧ ∀ x j, bound (e j) (wittSubspaceDef_612 (g x) (N x) (r x)) = T (x, j) :=
    ⟨_, (computable_eq_lem_1130 he).comp .snd ((computable_eq_lem_778 hg hN hr).comp .fst), fun _ _ => rfl⟩
  obtain ⟨m, hm, em⟩ : ∃ m, Computable m ∧ ∀ x,
      IsMvpolyPolyNeZeroPred (g x) (N x) ((List.range (d x + 1)).map fun j => D (x, j)).sum = m x :=
    ⟨_, computable_eq_lem_536 hg hN (computable_eq_lem_1308 (map (computable_eq_lem_14 (add hd (.const 1))) hD)), fun _ => rfl⟩
  obtain ⟨S, hS, coreArithmeticDef_1410⟩ : ∃ S : α × ℕ → ℕ, Computable S ∧ ∀ x j,
      ((List.range (T (x, j) + 1)).map (C j)).sum = S (x, j) :=
    ⟨_, computable_eq_lem_1308 (map (h := fun x n => C x.2 n) (computable_eq_lem_14 (add hT (.const 1)))
      (hC.comp (Computable.snd.comp .fst) .snd)), fun _ _ => rfl⟩
  simp only [coreArithmeticDef_1068, coreArithmeticDef_1504, mvpoly_poly_eq_lem_1066, coreArithmeticDef_430, eT, em, coreArithmeticDef_1410]
  fun_prop

theorem computable_eq_lem_806 (he : Computable₂ e) (hC : Computable₂ C) (hd : Computable d) :
    Computable fun x => coreArithmeticDef_1794 e C (g x) (N x) (d x) := by
  have level := computable_eq_lem_1268 hg hN hd
  unfold coreArithmeticDef_1794
  exact add (computable_eq_lem_444 hg hN he hC level) level

end CoreArithmeticNs2522
