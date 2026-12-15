import Mathlib
import Reductions.SchemesCurves.SchemesCurvesNs936SchemeClosedScheme
import Reductions.SchemesCurves.SchemesCurvesNs936Abs482

universe u

noncomputable section

namespace SchemesCurvesNs936

structure SchemesCurvesNs706 where
  prop_fld_1768 : ∀ T : SchemesCurvesNs932.{u},
    (∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → S.ArtinGaloisNs56) → ℕ → T.ArtinGaloisNs56
  prop_fld_2174 : ∀ T : SchemesCurvesNs932.{u},
    (∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → S.ArtinGaloisNs56) → T.ArtinGaloisNs56
  prop_fld_462 : ∀ T : SchemesCurvesNs932.{u},
    (∀ S : SchemesCurvesNs932.{u}, S.dim ≤ T.dim → ℕ → S.ArtinGaloisNs56) → T.ArtinGaloisNs56

namespace SchemesCurvesNs706

def coreArithmeticDef_1946 (B : SchemesCurvesNs706.{u}) (L : SchemesCurvesNs54.{u}) (j : ℕ) :
    SchemesCurvesNs54.{u} :=
  fun T => B.prop_fld_1768 T (fun S _ => L S) j

theorem core_arithmetic_eq_lem_25016 (B : SchemesCurvesNs706.{u}) (L : SchemesCurvesNs54.{u}) (j : ℕ)
    (T : SchemesCurvesNs932.{u}) :
    B.coreArithmeticDef_1946 L j T = B.prop_fld_1768 T (fun S _ => L S) j := rfl

def coreArithmeticDef_1574 (B : SchemesCurvesNs706.{u}) (D : ℕ → SchemesCurvesNs54.{u}) :
    SchemesCurvesNs54.{u} :=
  fun T => B.prop_fld_462 T (fun S _ j => D j S)

theorem core_arithmetic_eq_lem_970 (B : SchemesCurvesNs706.{u}) (D : ℕ → SchemesCurvesNs54.{u})
    (T : SchemesCurvesNs932.{u}) :
    B.coreArithmeticDef_1574 D T = B.prop_fld_462 T (fun S _ j => D j S) := rfl

def coreArithmeticDef_2910 (B : SchemesCurvesNs706.{u}) (A : SchemesCurvesNs54.{u}) :
    SchemesCurvesNs54.{u} :=
  fun T => B.prop_fld_2174 T (fun S _ => A S)

theorem core_arithmetic_eq_lem_21632 (B : SchemesCurvesNs706.{u}) (A : SchemesCurvesNs54.{u})
    (T : SchemesCurvesNs932.{u}) :
    B.coreArithmeticDef_2910 A T = B.prop_fld_2174 T (fun S _ => A S) := rfl

def matrix_linear_eq_lem_192 (B : SchemesCurvesNs706.{u}) (L : SchemesCurvesStruct160.{u}) : SchemesCurvesStruct160.{u} where
  prop_fld_2174 := B.coreArithmeticDef_2910 (B.coreArithmeticDef_1574 (fun j => B.coreArithmeticDef_1946 L.prop_fld_2174 j))
  prop_fld_462 := B.coreArithmeticDef_1574 (fun j => B.coreArithmeticDef_1946 L.prop_fld_2174 j)

@[simp] theorem core_arithmetic_eq_lem_22766 (B : SchemesCurvesNs706.{u}) (L : SchemesCurvesStruct160.{u}) :
    (B.matrix_linear_eq_lem_192 L).prop_fld_462 = B.coreArithmeticDef_1574 (fun j => B.coreArithmeticDef_1946 L.prop_fld_2174 j) := rfl

@[simp] theorem core_arithmetic_eq_lem_15862 (B : SchemesCurvesNs706.{u}) (L : SchemesCurvesStruct160.{u}) :
    (B.matrix_linear_eq_lem_192 L).prop_fld_2174 =
      B.coreArithmeticDef_2910 (B.coreArithmeticDef_1574 (fun j => B.coreArithmeticDef_1946 L.prop_fld_2174 j)) := rfl

def absDef_428 (B : SchemesCurvesNs706.{u}) : ℕ → SchemesCurvesStruct160.{u}
  | 0 => schemesCurvesDef_290.{u}
  | n + 1 => B.matrix_linear_eq_lem_192 (B.absDef_428 n)

def coreArithmeticDef_190 (B : SchemesCurvesNs706.{u}) (n : ℕ) : SchemesCurvesStruct160.{u} := B.matrix_linear_eq_lem_192 (B.absDef_428 n)

@[simp] theorem core_arithmetic_eq_lem_5296 (B : SchemesCurvesNs706.{u}) :
    B.absDef_428 0 = schemesCurvesDef_290.{u} := rfl

theorem core_arithmetic_eq_lem_4622 (B : SchemesCurvesNs706.{u}) (n : ℕ) :
    B.coreArithmeticDef_190 n = B.matrix_linear_eq_lem_192 (B.absDef_428 n) := rfl

@[simp] theorem core_arithmetic_eq_lem_5910 (B : SchemesCurvesNs706.{u}) (n : ℕ) :
    B.absDef_428 (n + 1) = B.coreArithmeticDef_190 n := rfl

def coreArithmeticDef_146 (B : SchemesCurvesNs706.{u}) (n : ℕ) (j : ℕ) : SchemesCurvesNs54.{u} :=
  B.coreArithmeticDef_1946 (B.absDef_428 n).prop_fld_2174 j

theorem core_arithmetic_eq_lem_19478 (B : SchemesCurvesNs706.{u}) (n : ℕ) :
    (B.coreArithmeticDef_190 n).prop_fld_462 = B.coreArithmeticDef_1574 (fun j => B.coreArithmeticDef_146 n j) := rfl

theorem core_arithmetic_eq_lem_9772 (B : SchemesCurvesNs706.{u}) (n : ℕ) :
    (B.coreArithmeticDef_190 n).prop_fld_2174 = B.coreArithmeticDef_2910 (B.coreArithmeticDef_190 n).prop_fld_462 := rfl

structure CoreArithmeticStruct52 (B : SchemesCurvesNs706.{u}) : Prop where
  prop_fld_1842 : ∀ (n : ℕ) (L O : SchemesCurvesNs54.{u}),
    SchemesCurvesNs734 (fun d => d < n) L O →
    ∀ j : ℕ, SchemesCurvesNs880 (fun d => d ≤ n) j (B.coreArithmeticDef_1946 L j) L
  prop_fld_1280 : ∀ (n : ℕ) (L O : SchemesCurvesNs54.{u}),
    SchemesCurvesNs734 (fun d => d < n) L O →
    SchemesCurvesNs544 (fun d => d ≤ n) (fun j => B.coreArithmeticDef_1946 L j)
  prop_fld_1680 : ∀ (n : ℕ) (A L : SchemesCurvesNs54.{u}),
    SchemesCurvesNs436 (fun d => d ≤ n) A L →
    SchemesCurvesNs734 (fun d => d ≤ n) (B.coreArithmeticDef_2910 A) A
  prop_fld_2306 : ∀ (n : ℕ) (D : ℕ → SchemesCurvesNs54.{u}) (L O : SchemesCurvesNs54.{u}),
    SchemesCurvesNs734 (fun d => d < n) L O →
    (∀ j : ℕ, SchemesCurvesNs880 (fun d => d ≤ n) j (D j) L) →
    SchemesCurvesNs544 (fun d => d ≤ n) D →
    SchemesCurvesNs436 (fun d => d ≤ n) (B.coreArithmeticDef_1574 D) L

private theorem core_arithmetic_eq_lem_1356 (B : SchemesCurvesNs706.{u}) (L L' : SchemesCurvesStruct160.{u})
    (T : SchemesCurvesNs932.{u})
    (h : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → L.prop_fld_2174 S = L'.prop_fld_2174 S) :
    (B.matrix_linear_eq_lem_192 L).prop_fld_462 T = (B.matrix_linear_eq_lem_192 L').prop_fld_462 T := by
  have h_eq_hyp_9734 : (fun (S : SchemesCurvesNs932.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.coreArithmeticDef_1946 L.prop_fld_2174 j S)
      = (fun (S : SchemesCurvesNs932.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.coreArithmeticDef_1946 L'.prop_fld_2174 j S) := by
    funext S hS j
    have hinner : (fun (S' : SchemesCurvesNs932.{u}) (_ : S'.dim < S.dim) => L.prop_fld_2174 S')
        = (fun (S' : SchemesCurvesNs932.{u}) (_ : S'.dim < S.dim) => L'.prop_fld_2174 S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.prop_fld_1768 S (fun S' _ => L.prop_fld_2174 S') j
        = B.prop_fld_1768 S (fun S' _ => L'.prop_fld_2174 S') j
    exact congrArg (fun f => B.prop_fld_1768 S f j) hinner
  show B.prop_fld_462 T (fun S _ j => B.coreArithmeticDef_1946 L.prop_fld_2174 j S)
      = B.prop_fld_462 T (fun S _ j => B.coreArithmeticDef_1946 L'.prop_fld_2174 j S)
  exact congrArg (B.prop_fld_462 T) h_eq_hyp_9734

private theorem core_arithmetic_eq_lem_19306 (B : SchemesCurvesNs706.{u}) (L L' : SchemesCurvesStruct160.{u})
    (T : SchemesCurvesNs932.{u})
    (h : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim → L.prop_fld_2174 S = L'.prop_fld_2174 S) :
    (B.matrix_linear_eq_lem_192 L).prop_fld_2174 T = (B.matrix_linear_eq_lem_192 L').prop_fld_2174 T := by
  have h_eq_hyp_9734 : (fun (S : SchemesCurvesNs932.{u}) (_ : S.dim ≤ T.dim) => (B.matrix_linear_eq_lem_192 L).prop_fld_462 S)
      = (fun (S : SchemesCurvesNs932.{u}) (_ : S.dim ≤ T.dim) => (B.matrix_linear_eq_lem_192 L').prop_fld_462 S) := by
    funext S hS
    exact core_arithmetic_eq_lem_1356 B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.prop_fld_2174 T (fun S _ => (B.matrix_linear_eq_lem_192 L).prop_fld_462 S)
      = B.prop_fld_2174 T (fun S _ => (B.matrix_linear_eq_lem_192 L').prop_fld_462 S)
  exact congrArg (B.prop_fld_2174 T) h_eq_hyp_9734

private theorem core_arithmetic_le_lem_4118 (B : SchemesCurvesNs706.{u}) :
    ∀ (d : ℕ) (T : SchemesCurvesNs932.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.absDef_428 m).prop_fld_2174 T = (B.absDef_428 M).prop_fld_2174 T ∧
        (B.absDef_428 m).prop_fld_462 T = (B.absDef_428 M).prop_fld_462 T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim →
          (B.absDef_428 m').prop_fld_2174 S = (B.absDef_428 M').prop_fld_2174 S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨core_arithmetic_eq_lem_19306 B (B.absDef_428 m') (B.absDef_428 M') T h0,
        core_arithmetic_eq_lem_1356 B (B.absDef_428 m') (B.absDef_428 M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : SchemesCurvesNs932.{u}, S.dim < T.dim →
          (B.absDef_428 m').prop_fld_2174 S = (B.absDef_428 M').prop_fld_2174 S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨core_arithmetic_eq_lem_19306 B (B.absDef_428 m') (B.absDef_428 M') T h0,
        core_arithmetic_eq_lem_1356 B (B.absDef_428 m') (B.absDef_428 M') T h0⟩

private theorem core_arithmetic_lt_lem_592 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52)
    (n : ℕ) :
    SchemesCurvesNs734 (fun d => d < n) (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462 := by
  induction n with
  | zero => exact schemes_curves_prop_lem_392 _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have h_step_hyp_30152 : SchemesCurvesNs436 (fun d => d ≤ n) (B.coreArithmeticDef_190 n).prop_fld_462
          (B.absDef_428 n).prop_fld_2174 :=
        hB.prop_fld_2306 n (fun j => B.coreArithmeticDef_1946 (B.absDef_428 n).prop_fld_2174 j)
          (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462 ih
          (fun j => hB.prop_fld_1842 n (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462 ih j)
          (hB.prop_fld_1280 n (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462 ih)
      have hmax : SchemesCurvesNs734 (fun d => d ≤ n) (B.coreArithmeticDef_190 n).prop_fld_2174
          (B.coreArithmeticDef_190 n).prop_fld_462 :=
        hB.prop_fld_1680 n (B.coreArithmeticDef_190 n).prop_fld_462 (B.absDef_428 n).prop_fld_2174 h_step_hyp_30152
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem core_arithmetic_le_lem_1198 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52) (n : ℕ) :
    SchemesCurvesNs436 (fun d => d ≤ n) (B.coreArithmeticDef_190 n).prop_fld_462 (B.absDef_428 n).prop_fld_2174 :=
  hB.prop_fld_2306 n (fun j => B.coreArithmeticDef_1946 (B.absDef_428 n).prop_fld_2174 j)
    (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462
    (core_arithmetic_lt_lem_592 B hB n)
    (fun j => hB.prop_fld_1842 n (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462
      (core_arithmetic_lt_lem_592 B hB n) j)
    (hB.prop_fld_1280 n (B.absDef_428 n).prop_fld_2174 (B.absDef_428 n).prop_fld_462
      (core_arithmetic_lt_lem_592 B hB n))

theorem core_arithmetic_le_lem_1882 (B : SchemesCurvesNs706.{u}) (hB : B.CoreArithmeticStruct52) (n : ℕ) :
    SchemesCurvesNs734 (fun d => d ≤ n) (B.coreArithmeticDef_190 n).prop_fld_2174 (B.coreArithmeticDef_190 n).prop_fld_462 :=
  hB.prop_fld_1680 n (B.coreArithmeticDef_190 n).prop_fld_462 (B.absDef_428 n).prop_fld_2174
    (core_arithmetic_le_lem_1198 B hB n)

theorem core_arithmetic_eq_lem_19096 (B : SchemesCurvesNs706.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : SchemesCurvesNs932.{u}) (hT : T.dim ≤ n) :
    (B.coreArithmeticDef_190 N).prop_fld_2174 T = (B.coreArithmeticDef_190 n).prop_fld_2174 T :=
  (core_arithmetic_le_lem_4118 B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem core_arithmetic_eq_lem_5512 (B : SchemesCurvesNs706.{u}) (T : SchemesCurvesNs932.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.coreArithmeticDef_190 N).prop_fld_2174 T = (B.coreArithmeticDef_190 T.dim).prop_fld_2174 T :=
  core_arithmetic_eq_lem_19096 B hT T le_rfl

theorem core_arithmetic_eq_lem_17970 (B : SchemesCurvesNs706.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : SchemesCurvesNs932.{u}) (hT : T.dim ≤ n) :
    (B.coreArithmeticDef_190 N).prop_fld_462 T = (B.coreArithmeticDef_190 n).prop_fld_462 T :=
  (core_arithmetic_le_lem_4118 B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem core_arithmetic_eq_lem_7126 (B : SchemesCurvesNs706.{u}) (T : SchemesCurvesNs932.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.coreArithmeticDef_190 N).prop_fld_462 T = (B.coreArithmeticDef_190 T.dim).prop_fld_462 T :=
  core_arithmetic_eq_lem_17970 B hT T le_rfl

end SchemesCurvesNs706

end SchemesCurvesNs936
