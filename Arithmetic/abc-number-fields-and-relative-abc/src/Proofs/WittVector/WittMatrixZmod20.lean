import Proofs.WittVector.MeasureWittMatrix5

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4129
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 aux_sym_4249.AuxNs4096 aux_sym_5167.aux_sym_10058
open aux_sym_4249.aux_sym_1256 (aux_sym_7932 aux_sym_7019 aux_sym_2902 aux_sym_253 zmodPrimeDef_17 AuxNs413 Core)

namespace AuxNs6569

variable {p : ℕ} [Fact p.Prime] [NeZero p]

def matrixDef_83 {A : Type} [DecidableEq A] (a b : A) : Matrix Bool A ℤ :=
  Matrix.of fun β k => if k = (bif β then b else a) then 1 else 0

omit [Fact p.Prime] [NeZero p] in
theorem zmod_sum_lem_2 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} (Z : A → aux_sym_1797 → ZMod (p ^ n))
    (a b : A) :
    (fun β ω => ∑ k, ((matrixDef_83 a b β k : ℤ) : ZMod (p ^ n)) * Z k ω) =
        zmodDef_166 (Z a) (Z b) 0 := by
  funext β ω
  cases β <;> simp [matrixDef_83, zmodDef_166]

omit [NeZero p] in
theorem eq_of_matrix_lem_897 {A : Type} [Fintype A] [DecidableEq A] {a b : A} (hab : a ≠ b)
    (y : AuxNs265 p)
    (w : Matrix Unit A (AuxNs265 p)) (ha : w () a = 1) (hb : w () b = y)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) :
    matrixDef_132 y * (matrixDef_83 a b).map (Int.cast : ℤ → AuxNs265 p) = w := by
  ext u k
  obtain rfl : u = () := rfl
  by_cases hka : k = a
  · subst hka
    simp [Matrix.mul_apply, matrixDef_132, matrixDef_83, hab, ha]
  · by_cases aux_sym_8713 : k = b
    · subst aux_sym_8713
      simp [Matrix.mul_apply, matrixDef_132, matrixDef_83, hka, hb]
    · simp [Matrix.mul_apply, matrixDef_132, matrixDef_83, hka, aux_sym_8713, h0 k hka aux_sym_8713]

omit [NeZero p] in
theorem aux_lem_6330 (y : AuxNs265 p) : AuxNs564 (matrixDef_132 y) := by
  refine linearIndependent_unique_iff.2 fun h0 => ?_
  simpa [matrixDef_132] using congrFun h0 false

omit [Fact p.Prime] in
theorem of_zmod_lem_218 {A : Type} [Fintype A] [DecidableEq A] {n : ℕ} {Z : A → aux_sym_1797 → ZMod (p ^ n)}
    (aux_sym_5944 : AuxNs2909 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) : AuxNs2909 fun ω β =>
             zmodDef_166 (Z a) (Z b) 0 β ω := by
  have h := aux_sym_5944.comp (aux_sym_1256.aux_lem_30302 (AddMonoidHom.pi fun β : Bool =>
    Pi.evalAddMonoidHom (fun _ : A => ZMod (p ^ n)) (bif β then b else a)) fun c =>
      ⟨fun k => if k = b then c true else if k = a then c false else 0, by
        funext β
        cases β <;> simp [hab]⟩)
  convert h using 1
  funext ω β
  cases β <;> simp [zmodDef_166]

def zmodDef_240 (o m : ℕ) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) : ZMod (p ^ (m + 1)) :=
  ((x.val + p ^ (o + 1) * v.val : ℕ) : ZMod (p ^ (m + 1)))

omit [Fact p.Prime] in
theorem lt_of_zmod_lem_12 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    x.val + p ^ (o + 1) * v.val < p ^ (m + 1) := by
  have hx := ZMod.val_lt x
  have aux_sym_6589 : v.val + 1 ≤ p ^ (m - o) := ZMod.val_lt v
  calc x.val + p ^ (o + 1) * v.val < p ^ (o + 1) * (v.val + 1) := by rw [mul_add, mul_one]; omega
    _ ≤ p ^ (o + 1) * p ^ (m - o) := Nat.mul_le_mul_left _ aux_sym_6589
    _ = p ^ (m + 1) := by rw [← pow_add]; congr 1; omega

omit [Fact p.Prime] in
theorem eq_of_zmod_lem_165 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    (zmodDef_240 o m x v).val = x.val + p ^ (o + 1) * v.val := by
  rw [zmodDef_240, ZMod.val_natCast, Nat.mod_eq_of_lt (lt_of_zmod_lem_12 h x v)]

theorem zmod_bijective_lem_9 {o m : ℕ} (h : o ≤ m) :
    Function.Bijective fun aux_sym_1878 : ZMod (p ^ (o + 1)) × ZMod (p ^ (m - o)) =>
        zmodDef_240 o m aux_sym_1878.1 aux_sym_1878.2 := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun a b e => ?_, ?_⟩
  · have e' := congrArg ZMod.val e
    simp only [eq_of_zmod_lem_165 h] at e'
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
theorem eq_of_zmod_lem_151 {o m : ℕ} (h : o ≤ m) (x : ZMod (p ^ (o + 1))) (v : ZMod (p ^ (m - o))) :
    aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_240 o m x v) = x := by
  rw [aux_sym_1256.aux_sym_27, eq_of_zmod_lem_165 h, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul,
      add_zero,
    ZMod.natCast_zmod_val]

def zmodDef_104 (p o m : ℕ) : aux_sym_1797 → ZMod (p ^ (m + 1)) := fun ω =>
  zmodDef_240 o m (aux_sym_1256.aux_sym_271 (p ^ (o + 1)) 0 ω)
    (ZMod.castHom (pow_dvd_pow p (by omega : m - o ≤ m + 1)) (ZMod (p ^ (m - o)))
        (aux_sym_1256.aux_sym_271 (p ^ (m + 1)) 2 ω))

omit [Fact p.Prime] [NeZero p] in
theorem finset_lem_46 (o m : ℕ) :
    DependsOn (zmodDef_104 p o m) (({aux_sym_1256.aux_sym_225 (p ^ (o + 1)) 0, aux_sym_1256.aux_sym_225 (p ^ (m + 1)) 2} :
        Finset aux_sym_247) : Set aux_sym_247) :=
  fun x y e => by
    simp only [zmodDef_104, aux_sym_1256.aux_sym_271]
    rw [e _ (by simp), e _ (by simp)]

theorem aux_lem_14394 (q l : ℕ) :
    DependsOn (aux_sym_1256.aux_sym_271 q l) (({aux_sym_1256.aux_sym_225 q l} : Finset aux_sym_247) : Set aux_sym_247) :=
  fun x y e => by
    simp only [aux_sym_1256.aux_sym_271]
    rw [e _ (by simp)]

theorem aux_lem_15025 {q q' l l' : ℕ} (h : l ≠ l') :
    Disjoint ({aux_sym_1256.aux_sym_225 q l} : Finset aux_sym_247) {aux_sym_1256.aux_sym_225 q' l'} :=
  Finset.disjoint_singleton.2 fun e => h (congrArg Prod.snd e)

theorem aux_lem_11922 {o m : ℕ} (h : o ≤ m) :
    AuxNs2909 fun ω b => zmodDef_166 (zmodDef_104 p o m) (aux_sym_1256.aux_sym_271 (p ^ (m + 1)) 1) 0 b ω := by
  have two : ∀ k, 2 ≤ p ^ (k + 1) := fun k =>
    (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow (Nat.succ_ne_zero k) p)
  have aux_sym_10152 : ∀ k l : ℕ, AuxNs2909 (aux_sym_1256.aux_sym_271 (p ^ (k + 1)) l) := fun k l =>
    (aux_sym_1256.aux_iff_lem_1763.1 (aux_sym_1256.aux_lem_25377 (two k) (σ := Unit)
        ⟨fun _ => l, fun _ _ _ => rfl⟩)).1 ()
  have h_step_32407 : AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 (p ^ (o + 1)) 0)
      (aux_sym_1256.aux_sym_271 (p ^ (m + 1)) 2)) :=
    aux_sym_1256.aux_sym_3104.2 ⟨aux_sym_10152 o 0, aux_sym_10152 m 2,
      aux_sym_1256.of_finset_lem_76 (aux_lem_14394 _ _) (aux_lem_14394 _ _)
          (aux_lem_15025 (by decide))⟩
  have aux_sym_3246 : AuxNs2909 (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_352 (aux_sym_1256.aux_sym_271 (p ^ (o + 1)) 0)
      (aux_sym_1256.aux_sym_271 (p ^ (m + 1)) 2))
      (aux_sym_1256.aux_sym_271 (p ^ (m + 1)) 1)) :=
    aux_sym_1256.aux_sym_3104.2 ⟨h_step_32407, aux_sym_10152 m 1, aux_sym_1256.of_finset_lem_76
      (aux_sym_1256.aux_sym_1069.aux_lem_1273 (aux_lem_14394 _ _) (aux_lem_14394 _ _))
          (aux_lem_14394 _ _)
      (Finset.disjoint_union_left.2 ⟨aux_lem_15025 (by decide), aux_lem_15025 (by decide)⟩)⟩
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
    ((Equiv.ofBijective _ (zmod_bijective_lem_9 h)).prodCongr (Equiv.refl _)).trans
        (Equiv.boolArrowEquivProd _).symm
  have hu := (aux_sym_3246.comp (aux_sym_1256.aux_lem_30302 φ hφ)).comp (aux_sym_1256.aux_lem_18682 e)
  convert hu using 1
  funext ω b
  cases b <;> simp [zmodDef_166, zmodDef_104, φ, e]

end AuxNs6569

open AuxNs6569 in
theorem aux_lem_18028 : AuxNs6569 := by
  intro hS p _ _ W _ D S U lam m hU hI ok o ho ξ aux_sym_444 hξ h_step_26704 A _ _ Z w aux_sym_5944 _ h_step_38439
  obtain ⟨a, b, c, t, hab, ha, hb, h0⟩ := h_step_38439
  set y := (p : AuxNs265 p) ^ c * WittVector.teichmuller p t
  have hm : o + 1 ≤ m + 1 := ho
  have hom : o ≤ m := Nat.lt_succ_iff.mp ho
  have aux_sym_9291 := eq_of_matrix_lem_897 hab y w ha hb h0
  have hV : AuxNs2909 fun ω β => zmodDef_166 (Z a) (Z b) 0 β ω := of_zmod_lem_218 aux_sym_5944 hab
  have h_step_28710 : AuxNs2909 fun ω α => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω) :=
      of_zmod_lem_24 aux_sym_5944 (k := fun _ => o + 1) fun _ => hm
  have hVr : AuxNs2909 fun ω β => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 (Z a) (Z b) 0 β ω) :=
    of_zmod_lem_24 hV (k := fun _ => o + 1) fun _ => hm
  have e1 : ξ Z w (Pi.single ((), ⟨o, ho⟩) 1) =
      ξ (zmodDef_166 (Z a) (Z b) 0) (matrixDef_132 y) (Pi.single ((), ⟨o, ho⟩) 1) := by
    have e := hξ.2.pull Z (matrixDef_83 a b) (matrixDef_132 y) (Pi.single ((), ⟨o, ho⟩) 1) aux_sym_5944
      (by convert hV using 1; funext ω β; exact congrFun (congrFun (zmod_sum_lem_2 Z a b) β) ω)
          (aux_lem_6330 y)
    rw [zmod_sum_lem_2, aux_sym_9291] at e
    exact e.symm
  have e2 : aux_sym_444 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) w (Pi.single ((), Fin.last o) 1) =
      aux_sym_444 (fun β ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 (Z a) (Z b) 0 β ω)) (matrixDef_132 y)
        (Pi.single ((), Fin.last o) 1) := by
    have hr : zmodDef_166 (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z a ω))
        (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z b ω)) 0 =
        fun β ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 (Z a) (Z b) 0 β ω) := by
      funext β ω
      cases β <;> simp [zmodDef_166]
    have e := h_step_26704.2.pull (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) (matrixDef_83 a b) (matrixDef_132 y)
      (Pi.single ((), Fin.last o) 1) h_step_28710
      (by
        convert hVr using 1
        funext ω β
        exact (congrFun (congrFun (zmod_sum_lem_2 (fun α ω => aux_sym_1256.aux_sym_27 p (o + 1) (Z α ω)) a b) β)
            ω).trans
          (congrFun (congrFun hr β) ω))
      (aux_lem_6330 y)
    rw [zmod_sum_lem_2, aux_sym_9291, hr] at e
    exact e.symm
  rw [e1, e2]
  let ι : ℕ ↪ ℕ := Function.Embedding.refl ℕ
  have aux_sym_1305 : aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) = aux_sym_1256.aux_sym_271 (p ^ (o + 1)) 0 := aux_sym_1256.finsupp_eq_lem_8 ι 0
  have f1 : aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m) = aux_sym_1256.aux_sym_271 (p ^ (m + 1)) 1 := aux_sym_1256.finsupp_eq_lem_8 ι 1
  have H2 : AuxNs2909 fun ω β => zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 β ω := by
    rw [f1]
    exact aux_lem_11922 hom
  obtain ⟨g, hg⟩ := aux_sym_1256.conj' H2.1 hV.1 (aux_sym_1256.aux_sym_1069.aux_lem_22646 H2 hV)
  have back : ∀ β ω, zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 β (g.1.symm ω) =
      zmodDef_166 (Z a) (Z b) 0 β ω :=
    fun β ω => congrFun (congrFun hg ω) β
  have H1 : (fun ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_104 p o m ω)) = aux_sym_4243 ι (aux_sym_253 0 : aux_sym_7019 p o) := by
    funext ω
    rw [aux_sym_1305]
    exact eq_of_zmod_lem_151 hom _ _
  have h_step_55433 : ∃ I : Finset aux_sym_247, aux_sym_6593 p m ι 1 ∉ I ∧ DependsOn (zmodDef_104 p o m) (I : Set aux_sym_247) :=
    by
    refine ⟨_, fun hmem => ?_, finset_lem_46 o m⟩
    rcases Finset.mem_insert.1 hmem with e | e
    · have e' : (1 : ℕ) = 0 := congrArg Prod.snd e
      omega
    · have e' : (1 : ℕ) = 2 := congrArg Prod.snd (Finset.mem_singleton.1 e)
      omega
  have h_step_45601 : AuxNs2909 fun ω β => aux_sym_1256.aux_sym_27 p (o + 1)
      (zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 β ω) :=
    of_zmod_lem_24 H2 (k := fun _ => o + 1) fun _ => hm
  have aux_sym_1323 := hξ.2.aux_sym_2144 (zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0) (matrixDef_132 y)
      (Pi.single ((), ⟨o, ho⟩) 1) g H2
    (aux_lem_6330 y)
  have aux_sym_1492 := h_step_26704.2.aux_sym_2144 (fun β ω => aux_sym_1256.aux_sym_27 p (o + 1)
      (zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 β ω))
    (matrixDef_132 y) (Pi.single ((), Fin.last o) 1) g h_step_45601 (aux_lem_6330 y)
  have v1 : (fun β => aux_decl_574 g (zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 β)) =
      zmodDef_166 (Z a) (Z b) 0 := by
    funext β ω
    exact back β ω
  have v2 : (fun β => aux_decl_574 g fun ω => aux_sym_1256.aux_sym_27 p (o + 1)
      (zmodDef_166 (zmodDef_104 p o m) (aux_sym_4243 ι (aux_sym_253 1 : aux_sym_7019 p m)) 0 β ω)) =
      fun β ω => aux_sym_1256.aux_sym_27 p (o + 1) (zmodDef_166 (Z a) (Z b) 0 β ω) := by
    funext β ω
    exact congrArg (aux_sym_1256.aux_sym_27 p (o + 1)) (back β ω)
  rw [v1] at aux_sym_1323
  rw [v2] at aux_sym_1492
  refine (aux_sym_1492.symm.trans ?_).trans aux_sym_1323
  exact congrArg (g • ·) (hS p W D S U lam m hU hI ok o ho ξ aux_sym_444 ι
      (zmodDef_104 p o m) c t hξ h_step_26704 H1 h_step_55433 H2)

end aux_sym_5167.aux_sym_10058.AuxNs4129
