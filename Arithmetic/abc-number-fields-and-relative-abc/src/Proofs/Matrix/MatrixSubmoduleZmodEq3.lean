import Proofs.WittVector.WittMatrixLinearMap3
import Proofs.WittVector.WittMatrixDet18
import Proofs.WittVector.WittMatrixDetLe2

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs2258
open aux_sym_1256 MeasureSubmoduleNs3 aux_sym_7945

variable {p m : ℕ}

theorem aux_eq_lem_7881 (l : ℕ) : (hyp (1 : aux_sym_2902 p m) l ⊓ low p m (l + 1) : aux_sym_10453 p m) = low p m l := by
  ext v
  simp only [Submodule.mem_inf, SubmoduleFilterNs.aux_iff_lem_1179, low, Finsupp.mem_supported',
      Set.mem_Iio, not_lt]
  constructor
  · rintro ⟨h₁, h₂⟩ x hx
    rcases hx.eq_or_lt with rfl | hx
    · exact h₁
    · exact h₂ x hx
  · intro h
    exact ⟨h l le_rfl, fun x hx => h x (Nat.le_of_succ_le hx)⟩

theorem aux_mem_lem_139 {l k : ℕ} (hk : l + 1 ≤ k) : (aux_sym_253 k : aux_sym_7019 p m) ∈ hyp (1 : aux_sym_2902 p m) l := by
  rw [SubmoduleFilterNs.aux_iff_lem_1179]
  simp [Finsupp.single_apply]
  omega

end AuxNs2258

open aux_sym_1256 MeasureSubmoduleNs3 aux_sym_7945 AuxNs2258 in
theorem aux_sym_948 : AuxNs2258 := by
  intro p _ _ W _ D S U lam m ι l _ _ ok
  set E := aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)
  set I₀ := finsetDef_233 (p ^ (m + 1)) ι l
  set B := aux_sym_4518 (Finset.range l) fun k => S.co (aux_sym_9676 U) lam (m + 1) (aux_sym_4243 ι (aux_sym_253 k : aux_sym_7019 p m))
  have h_step_36295 := aux_lem_6079 S ok.pf (aux_lem_19671 (ι := ι) (m := m) l) lam
  have h_step_43388 : DependsOn E ({aux_sym_6593 p m ι l} : Finset aux_sym_247) :=
      of_finset_lem_47 (Finset.mem_singleton_self _)
  have aux_sym_5718 := finset_lem_12 (fun k => aux_lem_6079 S ok.pf (aux_lem_19671 (ι := ι) (m := m) k) lam) l
  have h_step_6602 := aux_lem_26873 (ι := ι) S ok.pf (le_refl (low p m l))
  have union : finsetDef_233 (p ^ (m + 1)) ι (l + 1) = {aux_sym_6593 p m ι l} ∪ I₀ := by
    rw [aux_eq_lem_1648, Finset.union_comm]
    simp [finsetDef_354]
    rfl
  have aux_sym_9193 : Disjoint ({aux_sym_6593 p m ι l} : Finset aux_sym_247) I₀ := by
    simpa [finsetDef_354] using (aux_lem_31894 (ι := ι) (p ^ (m + 1)) l).symm
  have h_step_44930 : I₀ ⊆ finsetDef_233 (p ^ (m + 1)) ι (l + 1) := union ▸ Finset.subset_union_right
  have h_step_41206 := (h_step_6602.aux_sym_7447 (of_finset_lem_354 _)).mono h_step_44930
  have h_step_36970 := (aux_sym_5718.2.aux_sym_7447 (of_finset_lem_354 _)).mono h_step_44930
  have h_step_38911 := (aux_lem_15738 (Nat.lt_succ_self l) h_step_36295.2).aux_sym_7447 (of_finset_lem_354 _)
  have h_step_14395 := (aux_sym_9660 (W := W) ⟨_, of_finset_lem_354 I₀⟩).aux_sym_7447 (of_finset_lem_354 I₀) |>.mono h_step_44930
  have swap := (dist_eq_lem_155 (aux_lem_6768 (ι := ι) (m := m) l) aux_sym_610 h_step_36295.1
      (by rw [aux_sym_3680]; exact h_step_36295.1)
    ((aux_lem_5172 _).1.zero) h_step_36295.2 h_step_6602 aux_sym_5718.2).2.2
  rw [aux_sym_3680, aux_sym_3680] at swap
  have range : (Finset.range (l + 1)).erase l = Finset.range l := by
    rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
  have eq : S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) l) =
      S.co (aux_sym_9676 U) lam (m + 1) E ⊞₂ lam • finsetDef_215 W {aux_sym_6593 p m ι l} := by
    rw [S.aux_eq_lem_11996 ok (d := l + 1) fun k hk => aux_mem_lem_139 hk, aux_eq_lem_7881, aux_sym_10109.finsetDef_187,
      S.finset_lem_79 ok (Nat.lt_succ_self l), range,
      eq_of_nnreal_finset_lem_4 h_step_41206 ((of_finset_lem_31 _).1.box _ h_step_38911 _ h_step_36970), swap, finset_lem_86 S ok.pf ok.le l,
      ← eq_of_nnreal_finset_lem_4 h_step_38911 ((of_finset_lem_31 _).1.smul lam _ h_step_14395), ← aux_sym_7451, aux_eq_lem_14088 aux_sym_9193, ← union]
  refine ⟨eq, ?_⟩
  rw [eq]
  exact (of_finset_lem_31 _).1.box _ (h_step_36295.2.aux_sym_7447 h_step_43388) _
      ((of_finset_lem_31 _).1.smul lam _ (DistNnrealNs3.of_finset_lem_296 _))

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

structure NnrealStruct (S : aux_sym_10109 D) (U : Set ℝ) (lam : ℝ≥0) (m : ℕ) where
  Ω : aux_sym_3844.{0} (aux_sym_7932 p)
  X : AuxNs2134 m Ω (integralPrimeNnrealDef p (aux_sym_9676 U) (aux_sym_9676 U))
  φ : Ω.toAuxStruct26.Hom W.M.toAuxStruct26
  hφ : aux_sym_3844.AuxNs2400 φ
  val : ∀ N, AuxNs3625 N → aux_sym_2222 hφ (X.ζ N) = S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ) N
  Λ : WittStruct X

def aux_sym_6703 (A : Type) [Fintype A] : A ↪ ℕ :=
  (Fintype.equivFin A).toEmbedding.trans
      ⟨fun k => k.val + 1, fun _ _ h => Fin.ext (Nat.succ_injective h)⟩

def finsuppSumDef_2 {A : Type} [Fintype A] (r : A → AuxNs265 p) : AuxNs5926 p :=
  ∑ k, Finsupp.single (aux_sym_6703 A k) (r k)

open Classical in
def aux_decl_333 {A : Type} [Fintype A] (m : ℕ) (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) : aux_sym_4202 :=
  if h : ∃ g : aux_sym_4202, ∀ k, aux_decl_574 g (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) =
      Z k then h.choose else 1

def nnrealFinsetDef_5 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) :
    matrixZmodNnrealDef_2 W (m + 1) :=
  fun {_ _} _ _ Z w a => aux_decl_333 m Z • aux_sym_1256.aux_sym_4518 Finset.univ fun α =>
      aux_sym_1256.aux_sym_4518 Finset.univ fun j : Fin (m + 1) =>
    a (α, j) • aux_sym_2222 R.hφ (R.Λ.line (finsuppSumDef_2 (w α)) ((j : ℕ) + 1))

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def auxDef_7036 : Prop := (primeDef_58 fun X => Nonempty (WittStruct X)) →
  primeNnrealDef_2 fun S U lam m => Nonempty (NnrealStruct S U lam m)

def zmodPrimeDef_20 : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (m : ℕ) {A : Type} [Fintype A]
    [DecidableEq A]
  (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))), AuxNs2909 (fun ω α => Z α ω) →
    ∀ k, aux_decl_574 (aux_decl_333 m Z) (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 (aux_sym_6703 A k) : aux_sym_7019 p m)) = Z k

def auxDef_6969 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m =>
  ∀ (R : NnrealStruct S U lam m) (h h' : aux_sym_4202) (g : aux_sym_2902 p m) (v : AuxNs5926 p) (j : ℕ), v 0 = 0 →
      v.auxDef_149 → j ≤ m + 1 →
    g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ l, v l ≠ 0 → aux_decl_574 h' (aux_sym_4243 (Function.Embedding.refl ℕ) (aux_sym_253 l : aux_sym_7019 p m)) =
      aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 l)))) →
    h' • aux_sym_2222 R.hφ (R.Λ.line v j) = h • aux_sym_2222 R.hφ (R.Λ.line (sumDef_236 g v) j)

def AuxNs3770 : Prop := auxDef_7597 → auxDef_6969

def AuxNs889 : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) {A A' : Type} [Fintype A] [DecidableEq A]
    [Fintype A']
  [DecidableEq A'] (Z : A' → aux_sym_1797 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ), AuxNs2909 (fun ω α => Z α ω) →
    AuxNs2909 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) →
    ∃ g : aux_sym_2902 p m, g.1 (aux_sym_253 0) = aux_sym_253 0 ∧ aux_sym_192 g (hyp 1 0) = hyp 1 0 ∧
      ∀ k, g.1 (aux_sym_253 (aux_sym_6703 A k)) = ∑ β, (L k β : ZMod (p ^ (m + 1))) • (aux_sym_253 (aux_sym_6703 A' β) : aux_sym_7019 p m)

def AuxNs2972 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U _ m =>
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ (m + 1))) a (α γ : σ) (i : ℕ)
    (χ : ZMod (p ^ (m + 1))), α ≠ γ → AuxNs2909 (fun ω α => E α ω) →
    (∀ k, aux_sym_5807 (fun j => a (α, j)) (k + i) ≤ aux_sym_5807 (fun j => a (γ, j)) k) →
    S.aux_sym_113 (aux_sym_9676 U) (m + 1) (Function.update E α fun ω =>
        E α ω + (p : ZMod (p ^ (m + 1))) ^ i * χ * E γ ω) a =
      S.aux_sym_113 (aux_sym_9676 U) (m + 1) E a

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

def zmodDef_255 : Prop := zmodPrimeDef_20 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R :
    NnrealStruct S U lam m,
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → aux_sym_1797 → ZMod (p ^ (m + 1))) a,
      AuxNs2909 (fun ω α => E α ω) →
    nnrealFinsetDef_5 R E 1 a = S.aux_sym_113 (aux_sym_9676 U) (m + 1) E a

def AuxNs3888 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1)))
    (w w' : Matrix σ A (AuxNs265 p)) a, AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w →
    (∀ α l, (p : AuxNs265 p) ^ (m + 1) ∣ w α l - w' α l) → nnrealFinsetDef_5 R Z w a = nnrealFinsetDef_5 R Z w' a

def AuxNs1119 : Prop := zmodPrimeDef_20 → auxDef_6969 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R :
    NnrealStruct S U lam m,
  ∀ {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1)))
      (w : Matrix σ A (AuxNs265 p)) a
    (g : aux_sym_4202), AuxNs2909 (fun ω α => Z α ω) → AuxNs564 w → g • nnrealFinsetDef_5 R Z w a =
        nnrealFinsetDef_5 R (fun α => aux_decl_574 g (Z α)) w a

def matrixZmodSumDef_3 : Prop := zmodPrimeDef_20 → auxDef_6969 → AuxNs889 →
    primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m =>
  ∀ R : NnrealStruct S U lam m, ∀ {A A' σ : Type} [Fintype A] [DecidableEq A] [Fintype A']
      [DecidableEq A'] [Fintype σ]
    (Z : A' → aux_sym_1797 → ZMod (p ^ (m + 1))) (L : Matrix A A' ℤ) (w : Matrix σ A (AuxNs265 p)) a,
        AuxNs2909 (fun ω α => Z α ω) →
    AuxNs2909 (fun ω α => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) → AuxNs564 w →
    nnrealFinsetDef_5 R (fun α ω => ∑ β, (L α β : ZMod (p ^ (m + 1))) * Z β ω) w a =
      nnrealFinsetDef_5 R Z (w * L.map (Int.cast : ℤ → AuxNs265 p)) a

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : zmodPrimeDef_17 p} {D : AuxNs413 W}

def auxDef_1091 {S : aux_sym_10109 D} {U : Set ℝ} {lam : ℝ≥0} {m : ℕ} (R : NnrealStruct S U lam m) (h : aux_sym_4202)
    (g : aux_sym_2902 p m) (a : ℕ) :
    AuxNs5727 W.M :=
  AuxNs5727.map (R.hφ.comp (W.fld_1840 h)) (AuxNs5727.map (R.X.act.aux_lem_29522 g) (R.X.aux_sym_1545 a))

def AuxNs3798 : Prop := primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) (h : aux_sym_4202) (g : aux_sym_2902 p m)
      (l : A),
    AuxNs2909 (fun ω α => Z α ω) → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ k, aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) = Z k) →
    ∀ a, (auxDef_1091 R h g (aux_sym_6703 A l)).AuxNs5301 (S.aux_sym_113 (aux_sym_9676 U) (m + 1) Z a)

def AuxNs1186 : Prop := zmodPrimeDef_20 → auxDef_6969 → primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R :
    NnrealStruct S U lam m,
  ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → aux_sym_1797 → ZMod (p ^ (m + 1))) (h : aux_sym_4202) (g : aux_sym_2902 p m)
      (l : A),
    AuxNs2909 (fun ω α => Z α ω) → g.1 (aux_sym_253 0) = aux_sym_253 0 → aux_sym_192 g (hyp 1 0) = hyp 1 0 →
    (∀ k, aux_decl_574 h (aux_sym_4243 (Function.Embedding.refl ℕ) (g.1 (aux_sym_253 (aux_sym_6703 A k)))) = Z k) →
    ∀ {σ : Type} [Fintype σ] (w : Matrix σ A (AuxNs265 p)) a (t : (aux_sym_7932 p)ˣ), AuxNs564 w →
      eventuallyFilterDef_6 p (fun D => auxDef_4375 ((auxDef_1091 R h g (aux_sym_6703 A l)).tor p D (auxDef_10369 D t)) • nnrealFinsetDef_5
          R Z w a)
        (nnrealFinsetDef_5 R Z (aux_sym_4969 l t w) a)

def AuxNs2264 : Prop := zmodPrimeDef_20 → auxDef_6969 → AuxNs3798 → AuxNs1186 → AuxNs2258 → matrixZmodPrimeDef_2 →
  primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
      (Z Z' : A → aux_sym_1797 → ZMod (p ^ (m + 1))),
    AuxNs2909 (fun ω α => Z α ω) → AuxNs2909 (fun ω α => Z' α ω) → ∃ V : B → aux_sym_1797 → ZMod (p ^ (m + 1)),
      AuxNs2909 (fun ω α => Sum.elim Z V α ω) ∧ AuxNs2909 (fun ω α => Sum.elim Z' V α ω) ∧
      ∀ b, ∃ N, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R) (Sum.elim Z V) (.inr b) N ∧
        matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R) (Sum.elim Z' V) (.inr b) N

def AuxNs898 : Prop := zmodPrimeDef_20 → auxDef_6969 → AuxNs3798 → AuxNs1186 → AuxNs2258 →
    matrixZmodPrimeDef_2 →
  primeNnrealDef_2 fun {p} _ _ {_} _ S U lam m => ∀ R : NnrealStruct S U lam m,
  ∀ (ι : ℕ ↪ ℕ) {A : Type} [Fintype A] [DecidableEq A] (i : A ↪ ℕ) (l : A)
      (c : A → ZMod (p ^ (m + 1))), c l = 1 →
    ∃ N, matrixZmodDef_40 (S.aux_sym_113 (aux_sym_9676 U) (m + 1)) (nnrealFinsetDef_5 R)
        (Function.update (fun k => aux_sym_4243 ι (aux_sym_253 (i k) : aux_sym_7019 p m)) l
            (aux_sym_4243 ι (∑ k, c k • aux_sym_253 (i k) : aux_sym_7019 p m))) l N ∧
      N.up = S.aux_sym_10683 (aux_sym_9676 U) lam ι (aux_sym_251 (∑ k, c k • aux_sym_253 (i k) : aux_sym_7019 p m)) ∧
      N.aux_sym_9054 = S.aux_sym_10683 (aux_sym_9676 U) lam ι (hyp (1 : aux_sym_2902 p m) (i l))

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

theorem aux_lem_7157 (data : auxDef_7036) (h_step_19636 : zmodPrimeDef_20) (move : AuxNs3770)
    (base : zmodDef_255)
    (congr : AuxNs3888) (aux_sym_2144 : AuxNs1119) (names : AuxNs889) (pull : matrixZmodSumDef_3) (aux_sym_10934 : AuxNs3798)
    (h_step_27800 : AuxNs1186) (aux_sym_2695 : AuxNs2264) (aux_sym_4519 : AuxNs2972) (second : AuxNs898)
    (h_step_35808 : AuxNs2258)
    (aux_sym_5190 : matrixZmodPrimeDef_2) : auxDef_3979 := by
  intro _ aux_sym_9758 lines p _ _ W _ D S U lam m hU hI ok
  have h_step_56152 : auxDef_6969 := move aux_sym_9758
  obtain ⟨R⟩ := data lines p W D S U lam m hU hI ok
  refine ⟨nnrealFinsetDef_5 R, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro σ _ _ E a hE
    exact base h_step_19636 p W D S U lam m hU hI ok R E a hE
  · intro A A' σ _ _ _ _ _ Z L w a aux_sym_5944 h_step_10613 hw
    exact pull h_step_19636 h_step_56152 names p W D S U lam m hU hI ok R Z L w a aux_sym_5944 h_step_10613 hw
  · intro A σ _ _ _ Z w a g aux_sym_5944 hw
    exact aux_sym_2144 h_step_19636 h_step_56152 p W D S U lam m hU hI ok R Z w a g aux_sym_5944 hw
  · intro A σ _ _ _ Z w w' a aux_sym_5944 hw hc
    exact congr p W D S U lam m hU hI ok R Z w w' a aux_sym_5944 hw hc
  · intro A _ _ Z l aux_sym_5944
    have e0 : (1 : aux_sym_2902 p m).1 (aux_sym_253 0) = aux_sym_253 0 := rfl
    have e1 : aux_sym_192 (1 : aux_sym_2902 p m) (hyp 1 0) = hyp 1 0 := Submodule.map_id _
    have spec : ∀ k, aux_decl_574 (aux_decl_333 m Z) (aux_sym_4243 (Function.Embedding.refl ℕ)
        ((1 : aux_sym_2902 p m).1 (aux_sym_253 (aux_sym_6703 A k)))) = Z k :=
      h_step_19636 p m Z aux_sym_5944
    exact ⟨_, aux_sym_10934 p W D S U lam m hU hI ok R Z _ 1 l aux_sym_5944 e0 e1 spec,
      h_step_27800 h_step_19636 h_step_56152 p W D S U lam m hU hI ok R Z _ 1 l aux_sym_5944 e0 e1 spec⟩
  · intro A B _ _ _ _ Z Z' aux_sym_5944 hZ'
    exact aux_sym_2695 h_step_19636 h_step_56152 aux_sym_10934 h_step_27800 h_step_35808 aux_sym_5190 p W D S U lam m hU hI ok R Z Z' aux_sym_5944 hZ'
  · intro σ _ _ E a α γ i χ ne hE hl
    exact aux_sym_4519 p W D S U lam m hU hI ok E a α γ i χ ne hE hl
  · intro ι A _ _ i l c hc
    exact second h_step_19636 h_step_56152 aux_sym_10934 h_step_27800 h_step_35808 aux_sym_5190 p W D S U lam m hU hI ok R ι i l c hc

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs4096

theorem aux_lem_16517 : auxDef_7036 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.aux_eq_lem_5389 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.aux_sym_9678; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs3770

theorem aux_eq_lem_8772 {Γ : Type} (a b : aux_sym_4202) (Z : aux_sym_1797 → Γ) : aux_decl_574 (a * b) Z = aux_decl_574 a (aux_decl_574 b Z) := by
  rfl

theorem aux_eq_lem_7773 {Γ : Type} (a : aux_sym_4202) (Z : aux_sym_1797 → Γ) : aux_decl_574 a⁻¹ (aux_decl_574 a Z) = Z := by
  rw [← aux_eq_lem_8772, inv_mul_cancel]
  rfl

end AuxNs3770

open AuxNs3770 in
theorem aux_lem_19132 : AuxNs3770 := by
  intro h_step_36402 p _ _ W _ D S U lam m hU hUI h_step_6258 R h h' g v j aux_sym_10642 hvu hj hg0 hgh h_step_55918
  have key := h_step_36402 aux_lem_12912 p W D S U lam m hU hUI h_step_6258
      (Function.Embedding.refl ℕ) R.Ω _ R.X R.φ R.hφ R.Λ (h⁻¹ * h') g v j
    R.val aux_sym_10642 hvu hj hg0 hgh (fun l hl => by rw [aux_eq_lem_8772, h_step_55918 l hl, aux_eq_lem_7773])
  rw [← key, smul_smul, mul_inv_cancel_left]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end

section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_5167.aux_sym_10058 aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

private theorem matrix_eq_of_prime_lem {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] [DecidableEq σ]
    (α : σ) :
    finsuppSumDef_2 ((1 : Matrix σ σ (AuxNs265 p)) α) = auxDef_546 (aux_sym_253 (aux_sym_6703 σ α) : aux_sym_7019 p m) := by
  have : Fact (1 < p ^ (m + 1)) := ⟨Nat.one_lt_pow (Nat.succ_ne_zero m) (Fact.out : p.Prime).one_lt⟩
  unfold finsuppSumDef_2 auxDef_546
  rw [Finset.sum_eq_single α (fun k _ hk => by simp [Matrix.one_apply_ne' hk]) (by simp)]
  simp only [Matrix.one_apply_eq, aux_sym_253, Finsupp.mapRange_single, ZMod.val_one, Nat.cast_one]

private theorem eq_zero_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    (aux_sym_253 (aux_sym_6703 σ α) : aux_sym_7019 p m) 0 = 0 := by
  simp [aux_sym_6703]

private theorem of_prime_lem_12 {p : ℕ} [Fact p.Prime] (m : ℕ) {σ : Type} [Fintype σ] (α : σ) :
    auxDef_11798 (aux_sym_253 (aux_sym_6703 σ α) : aux_sym_7019 p m) :=
  aux_lem_21015 (l := aux_sym_6703 σ α) (by simp)

private theorem aux_lem_17748 {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} [W.IsDense]
    (S : aux_sym_10109 D)
    {U : Set ℝ} {lam : ℝ≥0} (ok : AuxNs149 p (aux_sym_9676 U) lam) {m : ℕ} (g : aux_sym_4202) {a : aux_sym_7019 p m}
    (ha : auxDef_11798 a) {i : ℕ}
    (hi : i ≤ m + 1) :
    g • S.aux_sym_10683 (aux_sym_9676 U) lam (Function.Embedding.refl ℕ) (aux_decl_292 a i) =
      S.G (aux_sym_9676 U) (m + 1) i (aux_decl_574 g (aux_sym_4243 (Function.Embedding.refl ℕ) a)) := by
  rw [S.aux_eq_lem_9022 (aux_lem_21026 a i), S.aux_eq_lem_15536 ok.pf ha hi, (S.aux_sym_10068 ok.pf hi).eqv g _ (aux_lem_10788 ha)]

theorem aux_lem_868 : zmodDef_255 := by
  intro hC p _ _ W _ D S U lam m _ _ ok R σ _ _ E a hE
  unfold nnrealFinsetDef_5 aux_sym_10109.aux_sym_113
  rw [aux_sym_1256.eq_of_finset_lem_52]
  refine aux_sym_1256.aux_eq_lem_11186 fun α _ => ?_
  rw [aux_sym_1256.eq_of_finset_lem_52]
  refine aux_sym_1256.aux_eq_lem_11186 fun j _ => ?_
  have hj : (j : ℕ) + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.1 j.2)
  rw [smul_comm, matrix_eq_of_prime_lem m, R.Λ.int _ _ (eq_zero_of_prime_lem_5 m α) (of_prime_lem_12 m α) hj,
    R.val _ (.inl (aux_lem_21026 _ _)), aux_lem_17748 S ok _ (of_prime_lem_12 m α) hj, hC p m E hE α]

end aux_sym_5167.aux_sym_10058.AuxNs4129

end

end
