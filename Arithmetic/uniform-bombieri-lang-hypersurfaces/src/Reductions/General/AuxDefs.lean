import Mathlib
import Reductions.Scheme.SchemeSheafRingHom22
import Reductions.Scheme.SchemeSheafList60

universe u

noncomputable section

namespace AuxNs6572

structure AuxNs4980 where
  fld_2230 : ∀ T : AuxNs6492.{u},
    (∀ S : AuxNs6492.{u}, S.dim < T.dim → S.AuxNs274) → ℕ → T.AuxNs274
  fld_2703 : ∀ T : AuxNs6492.{u},
    (∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → S.AuxNs274) → T.AuxNs274
  fld_636 : ∀ T : AuxNs6492.{u},
    (∀ S : AuxNs6492.{u}, S.dim ≤ T.dim → ℕ → S.AuxNs274) → T.AuxNs274

namespace AuxNs4980

def auxDef_9332 (B : AuxNs4980.{u}) (L : AuxNs588.{u}) (j : ℕ) :
    AuxNs588.{u} :=
  fun T => B.fld_2230 T (fun S _ => L S) j

theorem aux_eq_lem_16137 (B : AuxNs4980.{u}) (L : AuxNs588.{u}) (j : ℕ)
    (T : AuxNs6492.{u}) :
    B.auxDef_9332 L j T = B.fld_2230 T (fun S _ => L S) j := rfl

def auxDef_7447 (B : AuxNs4980.{u}) (D : ℕ → AuxNs588.{u}) :
    AuxNs588.{u} :=
  fun T => B.fld_636 T (fun S _ j => D j S)

theorem aux_eq_lem_725 (B : AuxNs4980.{u}) (D : ℕ → AuxNs588.{u})
    (T : AuxNs6492.{u}) :
    B.auxDef_7447 D T = B.fld_636 T (fun S _ j => D j S) := rfl

def auxDef_14051 (B : AuxNs4980.{u}) (A : AuxNs588.{u}) :
    AuxNs588.{u} :=
  fun T => B.fld_2703 T (fun S _ => A S)

theorem aux_eq_lem_13930 (B : AuxNs4980.{u}) (A : AuxNs588.{u})
    (T : AuxNs6492.{u}) :
    B.auxDef_14051 A T = B.fld_2703 T (fun S _ => A S) := rfl

def aux_sym_302 (B : AuxNs4980.{u}) (L : AuxStruct195.{u}) : AuxStruct195.{u} where
  fld_2703 := B.auxDef_14051 (B.auxDef_7447 (fun j => B.auxDef_9332 L.fld_2703 j))
  fld_636 := B.auxDef_7447 (fun j => B.auxDef_9332 L.fld_2703 j)

@[simp] theorem aux_eq_lem_14676 (B : AuxNs4980.{u}) (L : AuxStruct195.{u}) :
    (B.aux_sym_302 L).fld_636 = B.auxDef_7447 (fun j => B.auxDef_9332 L.fld_2703 j) := rfl

@[simp] theorem aux_lem_20486 (B : AuxNs4980.{u}) (L : AuxStruct195.{u}) :
    (B.aux_sym_302 L).fld_2703 =
      B.auxDef_14051 (B.auxDef_7447 (fun j => B.auxDef_9332 L.fld_2703 j)) := rfl

def auxDef_10425 (B : AuxNs4980.{u}) : ℕ → AuxStruct195.{u}
  | 0 => auxDef_4490.{u}
  | n + 1 => B.aux_sym_302 (B.auxDef_10425 n)

def auxDef_616 (B : AuxNs4980.{u}) (n : ℕ) : AuxStruct195.{u} := B.aux_sym_302 (B.auxDef_10425 n)

@[simp] theorem aux_eq_lem_3517 (B : AuxNs4980.{u}) :
    B.auxDef_10425 0 = auxDef_4490.{u} := rfl

theorem aux_eq_lem_3137 (B : AuxNs4980.{u}) (n : ℕ) :
    B.auxDef_616 n = B.aux_sym_302 (B.auxDef_10425 n) := rfl

@[simp] theorem aux_eq_lem_3903 (B : AuxNs4980.{u}) (n : ℕ) :
    B.auxDef_10425 (n + 1) = B.auxDef_616 n := rfl

def auxDef_454 (B : AuxNs4980.{u}) (n : ℕ) (j : ℕ) : AuxNs588.{u} :=
  B.auxDef_9332 (B.auxDef_10425 n).fld_2703 j

theorem aux_eq_lem_12573 (B : AuxNs4980.{u}) (n : ℕ) :
    (B.auxDef_616 n).fld_636 = B.auxDef_7447 (fun j => B.auxDef_454 n j) := rfl

theorem aux_eq_lem_6280 (B : AuxNs4980.{u}) (n : ℕ) :
    (B.auxDef_616 n).fld_2703 = B.auxDef_14051 (B.auxDef_616 n).fld_636 := rfl

structure AuxStruct63 (B : AuxNs4980.{u}) : Prop where
  fld_2333 : ∀ (n : ℕ) (L O : AuxNs588.{u}),
    AuxStruct255 (fun d => d < n) L O →
    ∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (B.auxDef_9332 L j) L
  fld_1636 : ∀ (n : ℕ) (L O : AuxNs588.{u}),
    AuxStruct255 (fun d => d < n) L O →
    AuxNs3821 (fun d => d ≤ n) (fun j => B.auxDef_9332 L j)
  fld_2130 : ∀ (n : ℕ) (A L : AuxNs588.{u}),
    AuxNs3079 (fun d => d ≤ n) A L →
    AuxStruct255 (fun d => d ≤ n) (B.auxDef_14051 A) A
  fld_2882 : ∀ (n : ℕ) (D : ℕ → AuxNs588.{u}) (L O : AuxNs588.{u}),
    AuxStruct255 (fun d => d < n) L O →
    (∀ j : ℕ, AuxNs6162 (fun d => d ≤ n) j (D j) L) →
    AuxNs3821 (fun d => d ≤ n) D →
    AuxNs3079 (fun d => d ≤ n) (B.auxDef_7447 D) L

private theorem aux_eq_lem_980 (B : AuxNs4980.{u}) (L L' : AuxStruct195.{u})
    (T : AuxNs6492.{u})
    (h : ∀ S : AuxNs6492.{u}, S.dim < T.dim → L.fld_2703 S = L'.fld_2703 S) :
    (B.aux_sym_302 L).fld_636 T = (B.aux_sym_302 L').fld_636 T := by
  have h_step_55675 : (fun (S : AuxNs6492.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.auxDef_9332 L.fld_2703 j S)
      = (fun (S : AuxNs6492.{u}) (_ : S.dim ≤ T.dim) (j : ℕ) =>
        B.auxDef_9332 L'.fld_2703 j S) := by
    funext S hS j
    have hinner : (fun (S' : AuxNs6492.{u}) (_ : S'.dim < S.dim) => L.fld_2703 S')
        = (fun (S' : AuxNs6492.{u}) (_ : S'.dim < S.dim) => L'.fld_2703 S') := by
      funext S' h'
      exact h S' (lt_of_lt_of_le h' hS)
    show B.fld_2230 S (fun S' _ => L.fld_2703 S') j
        = B.fld_2230 S (fun S' _ => L'.fld_2703 S') j
    exact congrArg (fun f => B.fld_2230 S f j) hinner
  show B.fld_636 T (fun S _ j => B.auxDef_9332 L.fld_2703 j S)
      = B.fld_636 T (fun S _ j => B.auxDef_9332 L'.fld_2703 j S)
  exact congrArg (B.fld_636 T) h_step_55675

private theorem aux_eq_lem_12470 (B : AuxNs4980.{u}) (L L' : AuxStruct195.{u})
    (T : AuxNs6492.{u})
    (h : ∀ S : AuxNs6492.{u}, S.dim < T.dim → L.fld_2703 S = L'.fld_2703 S) :
    (B.aux_sym_302 L).fld_2703 T = (B.aux_sym_302 L').fld_2703 T := by
  have h_step_55675 : (fun (S : AuxNs6492.{u}) (_ : S.dim ≤ T.dim) => (B.aux_sym_302 L).fld_636 S)
      = (fun (S : AuxNs6492.{u}) (_ : S.dim ≤ T.dim) => (B.aux_sym_302 L').fld_636 S) := by
    funext S hS
    exact aux_eq_lem_980 B L L' S (fun S' h' => h S' (lt_of_lt_of_le h' hS))
  show B.fld_2703 T (fun S _ => (B.aux_sym_302 L).fld_636 S)
      = B.fld_2703 T (fun S _ => (B.aux_sym_302 L').fld_636 S)
  exact congrArg (B.fld_2703 T) h_step_55675

private theorem aux_le_lem_6329 (B : AuxNs4980.{u}) :
    ∀ (d : ℕ) (T : AuxNs6492.{u}), T.dim ≤ d → ∀ m M : ℕ, d < m → m ≤ M →
      (B.auxDef_10425 m).fld_2703 T = (B.auxDef_10425 M).fld_2703 T ∧
        (B.auxDef_10425 m).fld_636 T = (B.auxDef_10425 M).fld_636 T := by
  intro d
  induction d with
  | zero =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : AuxNs6492.{u}, S.dim < T.dim →
          (B.auxDef_10425 m').fld_2703 S = (B.auxDef_10425 M').fld_2703 S := by
        intro S hS
        exact absurd (lt_of_lt_of_le hS hT) (Nat.not_lt_zero _)
      exact ⟨aux_eq_lem_12470 B (B.auxDef_10425 m') (B.auxDef_10425 M') T h0,
        aux_eq_lem_980 B (B.auxDef_10425 m') (B.auxDef_10425 M') T h0⟩
  | succ d ih =>
      intro T hT m M hm hmM
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      obtain ⟨M', rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
      have h0 : ∀ S : AuxNs6492.{u}, S.dim < T.dim →
          (B.auxDef_10425 m').fld_2703 S = (B.auxDef_10425 M').fld_2703 S := by
        intro S hS
        exact (ih S (by omega) m' M' (by omega) (by omega)).1
      exact ⟨aux_eq_lem_12470 B (B.auxDef_10425 m') (B.auxDef_10425 M') T h0,
        aux_eq_lem_980 B (B.auxDef_10425 m') (B.auxDef_10425 M') T h0⟩

private theorem aux_lt_lem_874 (B : AuxNs4980.{u}) (hB : B.AuxStruct63)
    (n : ℕ) :
    AuxStruct255 (fun d => d < n) (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636 := by
  induction n with
  | zero => exact aux_lem_8392 _ (fun m => Nat.not_lt_zero m) _ _
  | succ n ih =>
      have h_step_26621 : AuxNs3079 (fun d => d ≤ n) (B.auxDef_616 n).fld_636
          (B.auxDef_10425 n).fld_2703 :=
        hB.fld_2882 n (fun j => B.auxDef_9332 (B.auxDef_10425 n).fld_2703 j)
          (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636 ih
          (fun j => hB.fld_2333 n (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636 ih j)
          (hB.fld_1636 n (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636 ih)
      have hmax : AuxStruct255 (fun d => d ≤ n) (B.auxDef_616 n).fld_2703
          (B.auxDef_616 n).fld_636 :=
        hB.fld_2130 n (B.auxDef_616 n).fld_636 (B.auxDef_10425 n).fld_2703 h_step_26621
      exact hmax.mono (fun d => d < n + 1) (fun m hm => Nat.lt_succ_iff.mp hm)

theorem aux_le_lem_1731 (B : AuxNs4980.{u}) (hB : B.AuxStruct63) (n : ℕ) :
    AuxNs3079 (fun d => d ≤ n) (B.auxDef_616 n).fld_636 (B.auxDef_10425 n).fld_2703 :=
  hB.fld_2882 n (fun j => B.auxDef_9332 (B.auxDef_10425 n).fld_2703 j)
    (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636
    (aux_lt_lem_874 B hB n)
    (fun j => hB.fld_2333 n (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636
      (aux_lt_lem_874 B hB n) j)
    (hB.fld_1636 n (B.auxDef_10425 n).fld_2703 (B.auxDef_10425 n).fld_636
      (aux_lt_lem_874 B hB n))

theorem aux_le_lem_2816 (B : AuxNs4980.{u}) (hB : B.AuxStruct63) (n : ℕ) :
    AuxStruct255 (fun d => d ≤ n) (B.auxDef_616 n).fld_2703 (B.auxDef_616 n).fld_636 :=
  hB.fld_2130 n (B.auxDef_616 n).fld_636 (B.auxDef_10425 n).fld_2703
    (aux_le_lem_1731 B hB n)

theorem aux_eq_lem_12352 (B : AuxNs4980.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : AuxNs6492.{u}) (hT : T.dim ≤ n) :
    (B.auxDef_616 N).fld_2703 T = (B.auxDef_616 n).fld_2703 T :=
  (aux_le_lem_6329 B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).1.symm

theorem aux_eq_lem_3659 (B : AuxNs4980.{u}) (T : AuxNs6492.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.auxDef_616 N).fld_2703 T = (B.auxDef_616 T.dim).fld_2703 T :=
  aux_eq_lem_12352 B hT T le_rfl

theorem aux_eq_lem_11616 (B : AuxNs4980.{u}) {n N : ℕ} (hnN : n ≤ N)
    (T : AuxNs6492.{u}) (hT : T.dim ≤ n) :
    (B.auxDef_616 N).fld_636 T = (B.auxDef_616 n).fld_636 T :=
  (aux_le_lem_6329 B n T hT (n + 1) (N + 1) (Nat.lt_succ_self n)
    (Nat.succ_le_succ hnN)).2.symm

theorem aux_eq_lem_4640 (B : AuxNs4980.{u}) (T : AuxNs6492.{u}) {N : ℕ}
    (hT : T.dim ≤ N) :
    (B.auxDef_616 N).fld_636 T = (B.auxDef_616 T.dim).fld_636 T :=
  aux_eq_lem_11616 B hT T le_rfl

end AuxNs4980

end AuxNs6572
