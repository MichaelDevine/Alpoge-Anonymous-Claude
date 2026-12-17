import Proofs.Polynomial.PolyPowerSeriesMatrixEq10
set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_5566
open Matrix aux_sym_6671.L
open aux_sym_7836 (AuxNs4060)
variable {n l : ℕ} {H : AuxNs4060 n l} {R : Type} [CommRing R]
open aux_sym_10 (aux_sym_87 auxDef_3015 AuxNs1249 aux_sym_7723)
open IsLocalRing
variable {Λ : AuxStruct24 l} {g g' θ θ' M : aux_sym_5046 n R} {y z : aux_sym_3583 n R} {J : Ideal R}

open Classical in
variable (H R Λ) in
def aux_sym_8100 (b : Fin n) : aux_sym_5046 n R := diagonal fun a => if H.wt a - H.wt b ∈ Λ then 1 else 0
theorem aux_iff_lem_1332 : g ∈ AuxStruct242 H R Λ ↔ ∀ b, g * aux_sym_8100 H R Λ b = aux_sym_8100 H R Λ b * g :=
  ⟨fun h b => Matrix.ext fun p q => by
    rw [aux_sym_8100, mul_diagonal, diagonal_mul, mul_comm]
    by_cases c : H.wt p - H.wt q ∈ Λ
    · have e : H.wt p - H.wt b ∈ Λ ↔ H.wt q - H.wt b ∈ Λ := by rw [← sub_add_sub_cancel _ (H.wt q)]; exact add_mem_cancel_left c
      exact (em (H.wt q - H.wt b ∈ Λ)).elim (fun d => by rw [if_pos d, if_pos (e.2 d)]) fun d => by rw [if_neg d, if_neg (mt e.1 d)]
    · rw [h p q c, mul_zero, mul_zero],
  fun h p q (c : _ ∉ Λ) => by
    have := congrFun₂ (h q) p q
    rwa [aux_sym_8100, mul_diagonal, diagonal_mul, if_neg c, if_pos (by simp), mul_one, zero_mul] at this⟩
theorem aux_eq_lem_12780 {P : aux_sym_5046 n R} (e : g * g' = 1) (h : g * P = P * g) : g' * P = P * g' := by
  rw [← mul_one (g' * P), ← e, mul_assoc, ← mul_assoc P, ← h, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul]
theorem aux_mem_lem_1933 (e : g * g' = 1) (h : g ∈ AuxStruct242 H R Λ) : g' ∈ AuxStruct242 H R Λ := aux_iff_lem_1332.2 fun b => aux_eq_lem_12780 e (aux_iff_lem_1332.1 h b)
theorem aux_sym_8465.aux_mem_lem_557 (γ : aux_sym_8465 H R) (hm : aux_sym_10576 H.L θ) (e : θ * θ' = 1) (k : θ ∈ aux_sym_7328 H R Λ) (hg : g ∈ G H Λ ⊤) : θ * g * θ' ∈ AuxStruct242 H R Λ :=
  aux_iff_lem_1332.2 fun b => by
    have e' := mul_eq_one_comm.1 e
    have q : ∀ y ∈ submoduleDef_96 H R Λ, Commute (ad H.L R y) (θ' * aux_sym_8100 H R Λ b * θ) := fun y a => by
      rw [Commute, SemiconjBy, mul_assoc _ θ, hm, mul_assoc θ' _ (_ * θ), ← mul_assoc (aux_sym_8100 H R Λ b), ← aux_iff_lem_1332.1 (aux_sym_3170 (k y a)), hm.aux_eq_lem_13733 e]
      simp only [← mul_assoc, e', one_mul]
    have := aux_sym_10.aux_lem_28196 (P := fun g => Commute g (θ' * aux_sym_8100 H R Λ b * θ)) (fun u _ => Matrix.ext fun p r => by
      obtain ⟨h, d, hd, h0, -, d2⟩ := γ.aux_decl_305
      have := congrFun₂ (q h fun a c => h0 a fun f => c (f ▸ zero_mem Λ)).eq p r
      rw [hd, mul_diagonal, diagonal_mul, mul_comm _ (d r), ← sub_eq_zero, ← sub_mul] at this
      rw [aux_sym_10.aux_sym_2003, mul_diagonal, diagonal_mul, mul_comm]
      exact (em (H.wt p = H.wt r)).elim (fun c => by rw [c]) fun c => by rw [(d2 p r c).mul_right_eq_zero.1 this, zero_mul, zero_mul])
      (fun i _ c a _ => ((Commute.one_left _).add_left ((q _ (aux_mem_lem_393 c)).smul_left _)).add_left (((q _ (aux_mem_lem_393 c)).pow_left 2).smul_left _))
      (fun _ _ => Commute.mul_left) hg
    rw [← mul_one (_ * aux_sym_8100 H R Λ b), ← e, mul_assoc θ g, mul_assoc θ, mul_assoc g, mul_assoc θ, ← mul_assoc _ θ θ', mul_assoc g, this.eq]
    simp only [← mul_assoc, e, one_mul]
variable (H Λ J) in
def submoduleDef_129 : Submodule R (aux_sym_3583 n R) := submoduleDef_96 H R Λ ⊓ .pi Set.univ fun _ => J
theorem aux_lem_9852 (h : ∀ i, y i ∈ J) (a b) : ad H.L R y a b ∈ J := by
  rw [ad, Matrix.sum_apply]; exact sum_mem fun i _ => J.mul_mem_right _ (h i)
theorem mem_of_ring_hom_lem_30 (σ : R →+* R) (s : ∀ b ∈ J, σ b ∈ J) (k : θ ∈ aux_sym_7328 H R Λ) (h : y ∈ submoduleDef_129 H Λ J) : θ *ᵥ (σ ∘ y) ∈ submoduleDef_129 H Λ J :=
  ⟨k _ (aux_mem_lem_16 σ h.1), fun a _ => show ∑ b, θ a b * σ (y b) ∈ J from J.sum_mem fun b _ => J.mul_mem_left _ (s _ (h.2 b trivial))⟩
section
variable (aux_sym_5952 : ∀ a ∈ J, ∀ b ∈ J, a * b = 0)
include aux_sym_5952
theorem aux_sym_5578 {N : aux_sym_5046 n R} (h : ∀ a b, M a b ∈ J) (h' : ∀ a b, N a b ∈ J) : M * N = 0 :=
  Matrix.ext fun _ _ => Matrix.mul_apply.trans (Finset.sum_eq_zero fun _ _ => aux_sym_5952 _ (h _ _) _ (h' _ _))
theorem aux_lem_8164 (h : y ∈ submoduleDef_129 H Λ J) (h' : z ∈ submoduleDef_129 H Λ J) : (1 + ad H.L R y) * (1 + ad H.L R z) = 1 + ad H.L R (y + z) := by
  rw [mul_add, mul_one, add_mul, one_mul, aux_sym_5578 aux_sym_5952 (aux_lem_9852 fun i => h.2 i trivial) (aux_lem_9852 fun i => h'.2 i trivial), add_zero, aux_sym_5935, add_assoc]
theorem aux_iff_lem_779 (h : ∀ a b, M a b ∈ J) (y) : (1 + M) * ad H.L R y = ad H.L R ((1 + M) *ᵥ y) * (1 + M) ↔
    ad H.L R (M *ᵥ y) = M * ad H.L R y - ad H.L R y * M := by
  rw [add_mulVec, one_mulVec, aux_sym_5935, add_mul, add_mul, mul_add, mul_add, one_mul, mul_one, mul_one,
    aux_sym_5578 aux_sym_5952 (aux_lem_9852 (y := M *ᵥ y) fun i => show ∑ b, M i b * y b ∈ J from J.sum_mem fun b _ => J.mul_mem_right _ (h i b)) h, add_zero, add_assoc, add_right_inj, eq_sub_iff_add_eq', eq_comm]
theorem aux_sym_8465.aux_eq_lem_5578 (γ : aux_sym_8465 H R) (hg : g ∈ aux_sym_7103 H R Λ.toAddSubmonoid) (h : idealDef_9 J g 1) : ∃ y ∈ submoduleDef_129 H Λ J, g = 1 + ad H.L R y := by
  obtain ⟨y, e⟩ := γ.aux_decl_300 fun i => (aux_iff_lem_779 aux_sym_5952 h _).1 (by rw [add_sub_cancel]; exact hg.1 _)
  refine ⟨y, ⟨fun _ => γ.aux_decl_429 (e ▸ sub_mem hg.2 (aux_mem_lem_911 (zero_mem Λ) _)), fun i _ => Ideal.Quotient.eq_zero_iff_mem.1 (congrFun
    ((γ.map (Ideal.Quotient.mk J)).inj (y := Ideal.Quotient.mk J ∘ y) ?_) i)⟩, by rw [← e, add_sub_cancel]⟩
  rw [← aux_eq_lem_10227, ← e]; exact Matrix.ext fun a b => Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
theorem aux_sym_8465.aux_mem_lem_1679 (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R) (h : y ∈ submoduleDef_129 H Λ J) : 1 + ad H.L R y ∈ G H Λ ⊤ := by
  have := isLocalHom_of_le_jacobson_bot J fun a b => Ideal.mem_jacobson_bot.2 fun c =>
    IsUnit.of_mul_eq_one (1 - a * c) (by linear_combination (-c * c) * aux_sym_5952 a b a b)
  have e := aux_lem_8164 aux_sym_5952 h (neg_mem h)
  rw [add_neg_cancel, aux_eq_zero_lem_1359, add_zero] at e
  have s := add_mem (aux_mem_lem_911 (zero_mem Λ) _ : (1 : aux_sym_5046 n R) ∈ AuxStruct242 H R Λ) (aux_sym_3170 h.1)
  refine γ.lift δ _ (Ideal.Quotient.mk_surjective (I := J)) (fun v => (aux_iff_lem_779 aux_sym_5952 (aux_lem_9852 fun i => h.2 i trivial) v).2 (aux_eq_lem_5927 _ _)) e s (aux_mem_lem_1933 e s) ?_
  rw [map_add, map_one, show (Ideal.Quotient.mk J).mapMatrix _ = 0 from Matrix.ext fun a b =>
    Ideal.Quotient.eq_zero_iff_mem.2 (aux_lem_9852 (fun i => h.2 i trivial) a b), add_zero]
  exact one_mem _
end
theorem aux_iff_lem_1830 : idealDef_9 J g g' ↔ (Ideal.Quotient.mk J).mapMatrix g = (Ideal.Quotient.mk J).mapMatrix g' :=
  ⟨fun h => Matrix.ext fun a b => Ideal.Quotient.eq.2 (h a b), fun h a b => Ideal.Quotient.eq.1 (congrFun₂ h a b)⟩
variable (γ : aux_sym_8465 H R) (δ : AuxNs1249 H R) (I : Ideal R) [IsAdicComplete I R]
include γ δ
theorem aux_sym_8465.aux_decl_25 {p : ℕ → aux_sym_5046 n R → Prop} (st : ∀ j, ∀ h ∈ G H Λ ⊤, p j h → ∃ h' ∈ G H Λ ⊤, p (j + 1) h' ∧ idealDef_9 (I ^ (j + 1)) h h')
    (hg : g ∈ G H Λ ⊤) (h0 : p 0 g) : ∃ h ∈ G H Λ ⊤, idealDef_9 I g h ∧ ∀ j, ∃ h', p j h' ∧ idealDef_9 (I ^ j) h' h := by
  choose! s s1 s2 aux_sym_7098 using st
  let f : ℕ → aux_sym_5046 n R := fun j => j.rec g s
  have f1 : ∀ j, f j ∈ G H Λ ⊤ ∧ p j (f j) := fun j => j.rec ⟨hg, h0⟩ fun j a => ⟨s1 j _ a.1 a.2, s2 j _ a.1 a.2⟩
  have f2 := fun j => aux_sym_7098 j _ (f1 j).1 (f1 j).2
  choose h hh using fun a b => IsPrecomplete.prec' (I := I) (fun j => f j a b) ((AdicCompletion.isAdicCauchy_iff I R _).2 fun j =>
    SModEq.sub_mem.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.pow_le_pow_right j.le_succ (f2 j a b)))
  have aux_sym_2616 : ∀ j, idealDef_9 (I ^ j) (f j) (of h) := fun j a b => by simpa [SModEq.sub_mem] using hh a b j
  have aux_sym_9157 : ∀ j, (Ideal.Quotient.mk (I ^ j)).mapMatrix (of h) ∈ G H Λ ⊤ := fun j => aux_iff_lem_1830.1 (aux_sym_2616 j) ▸ aux_sym_6413 _ γ.two (f1 j).1
  have z : ∀ a : R, (∀ j, Ideal.Quotient.mk (I ^ j) a = 0) → a = 0 := fun a e => IsHausdorff.haus' (I := I) a fun j =>
    SModEq.zero.2 (by rw [smul_eq_mul, Ideal.mul_top]; exact Ideal.Quotient.eq_zero_iff_mem.1 (e j))
  have := isLocalHom_of_le_jacobson_bot (I ^ 1) ((pow_one I).trans_le (IsAdicComplete.le_jacobson_bot I))
  obtain ⟨h', e⟩ := ((isUnit_iff_isUnit_det _).2 (isUnit_of_map_unit (Ideal.Quotient.mk (I ^ 1)) (of h).det (by
    rw [RingHom.map_det]; exact (isUnit_iff_isUnit_det _).1 ((γ.map (Ideal.Quotient.mk _)).aux_lem_22736 (aux_sym_9157 1)).1))).exists_right_inv
  have sh : of h ∈ AuxStruct242 H R Λ := fun a b c => z _ fun j => ((γ.map (Ideal.Quotient.mk _)).aux_le_lem_5300 (aux_sym_9157 j)).2 a b c
  refine ⟨of h, γ.lift δ _ Ideal.Quotient.mk_surjective (aux_lem_1673 fun i => sub_eq_zero.1 (Matrix.ext fun a b => z _ fun j => congrFun₂
    ((of_ring_hom_lem_21 (Ideal.Quotient.mk (I ^ j)) _ i).trans (sub_eq_zero.2 (((γ.map (Ideal.Quotient.mk _)).aux_le_lem_5300 (aux_sym_9157 j)).1 _))) a b)) e sh (aux_mem_lem_1933 e sh) (aux_sym_9157 1),
    pow_one I ▸ aux_iff_lem_1830.2 ((aux_iff_lem_1830.1 (f2 0)).trans (aux_iff_lem_1830.1 (aux_sym_2616 1))), fun j => ⟨_, (f1 j).2, aux_sym_2616 j⟩⟩
theorem aux_sym_8465.aux_sym_8473 (σ : R →+* R) (hσ : ∀ a ∈ I, σ a ∈ I) (hm : aux_sym_10576 H.L θ) (e : θ * θ' = 1) (k : θ ∈ aux_sym_7328 H R Λ) (hg : g * θ' ∈ G H Λ ⊤)
    (aux_sym_3958 : ∀ (A : Type) [CommRing A] [Algebra R A] (J : Ideal A) (τ : A →+* A), Function.Surjective (algebraMap R A) →
      τ.comp (algebraMap R A) = (algebraMap R A).comp σ → (∀ a ∈ I, ∀ b ∈ J, a • b = 0) → (∀ a ∈ J, ∀ b ∈ J, a * b = 0) → (∀ b ∈ J, τ b ∈ J) →
      ∀ y ∈ submoduleDef_129 H Λ J, ∀ h h' : aux_sym_5046 n A, h * h' = 1 → h * (algebraMap R A).mapMatrix g * τ.mapMatrix h' = (1 + ad H.L A y) * (algebraMap R A).mapMatrix θ →
        ∃ z ∈ submoduleDef_129 H Λ J, z + y = (algebraMap R A).mapMatrix θ *ᵥ (τ ∘ z))
    {h₀} (h0 : h₀ ∈ G H Λ ⊤) (h1 : idealDef_9 I (h₀ * g) (θ * σ.mapMatrix h₀)) : ∃ h ∈ G H Λ ⊤, idealDef_9 I h₀ h ∧ h * g = θ * σ.mapMatrix h := by
  have e' := mul_eq_one_comm.1 e
  have sp : ∀ j, I ^ j ≤ (I ^ j).comap σ := fun j => (Ideal.pow_right_mono (show I ≤ I.comap σ from hσ) j).trans (Ideal.le_comap_pow σ j)
  obtain ⟨h, a, b, c⟩ := γ.aux_decl_25 δ I (p := fun j h => idealDef_9 (I ^ (j + 1)) (h * g) (θ * σ.mapMatrix h)) (fun j h a b => by
    let π := Ideal.Quotient.mk (I ^ (j + 2))
    have sj : Function.Surjective π := Ideal.Quotient.mk_surjective
    let τ := Ideal.quotientMap _ σ (sp (j + 2))
    have t : τ.comp π = π.comp σ := Ideal.quotientMap_comp_mk _
    have m : ∀ a, π a ∈ (I ^ (j + 1)).map π ↔ a ∈ I ^ (j + 1) := fun a => Ideal.mem_quotient_iff_mem (Ideal.pow_le_pow_right (by omega))
    have z : ∀ a ∈ I, ∀ b ∈ (I ^ (j + 1)).map π, π a * b = 0 := fun a p => sj.forall.2 fun b q =>
      Ideal.Quotient.eq_zero_iff_mem.2 (pow_succ' I (j + 1) ▸ Ideal.mul_mem_mul p ((m b).1 q))
    have z' : ∀ a ∈ (I ^ (j + 1)).map π, ∀ b ∈ (I ^ (j + 1)).map π, a * b = 0 := sj.forall.2 fun a p => z a (Ideal.pow_le_self (by omega) ((m a).1 p))
    obtain ⟨h', a1, a2, a3⟩ := γ.aux_lem_3476 a
    have aux_sym_6438 := aux_sym_6413 σ γ.two a1
    obtain ⟨y, aux_sym_2778, y2⟩ := (γ.map π).aux_eq_lem_5578 z' (g := π.mapMatrix (h * (g * θ') * (θ * σ.mapMatrix h' * θ'))) (Λ := Λ)
      ⟨of_ring_hom_lem_175 π ((γ.aux_le_lem_5300 (mul_mem a hg)).1.mul ((hm.mul (γ.aux_le_lem_5300 aux_sym_6438).1).mul (hm.aux_decl_130 e))),
        aux_lem_13832 π (aux_mem_lem_1909 (γ.aux_le_lem_5300 (mul_mem a hg)).2 (γ.aux_mem_lem_557 hm e k aux_sym_6438) (aux_sym_10.aux_mem_lem_19 Λ))⟩ fun p q => by
      rw [← map_one π.mapMatrix, ← map_sub]
      refine (m _).2 (aux_iff_lem_1830.2 ?_ p q)
      rw [← mul_assoc h, mul_assoc, mul_assoc θ, ← mul_assoc θ', e', one_mul, map_mul, aux_iff_lem_1830.1 b, ← map_mul,
        aux_sym_10.aux_eq_lem_16063 e (by rw [← map_mul, a2, map_one])]
    replace y2 : π.mapMatrix h * π.mapMatrix g * τ.mapMatrix (π.mapMatrix h') = (1 + ad H.L _ y) * π.mapMatrix θ := by
      rw [← y2, aux_decl_370, t, ← aux_decl_370, ← map_mul, ← map_mul, ← map_mul]
      simp only [mul_assoc, ← mul_assoc θ' θ, e', one_mul, mul_one]
    obtain ⟨v, v1, v2⟩ := aux_sym_3958 _ _ τ sj t z z' (sj.forall.2 fun b q => (m _).2 (sp _ ((m b).1 q))) y aux_sym_2778 _ _ (by rw [← map_mul, a2, map_one]) y2
    have := isLocalHom_of_le_jacobson_bot (I ^ (j + 2)) ((Ideal.pow_le_self (by omega)).trans (IsAdicComplete.le_jacobson_bot I))
    obtain ⟨r, r1, r2⟩ := aux_lem_1765 π γ.two sj ((γ.map π).aux_mem_lem_1679 z' (δ.map π) v1)
    refine ⟨_, mul_mem r1 a, aux_iff_lem_1830.2 (show π.mapMatrix _ = π.mapMatrix _ from ?_), aux_iff_lem_1830.2 ?_⟩
    · rw [map_mul _ θ, aux_decl_370, ← t, ← aux_decl_370, ← mul_one (π.mapMatrix (r * h * g)), ← map_one (τ.comp π).mapMatrix, ← a3, ← aux_decl_370]
      simp only [map_mul, r2, ← mul_assoc]
      rw [mul_assoc (1 + _), mul_assoc (1 + _), y2, ← mul_assoc, aux_lem_8164 z' v1 aux_sym_2778, v2, map_add, map_one, aux_eq_lem_10227, mul_add, add_mul, of_ring_hom_lem_175 π hm,
        one_mul, mul_one]
      rfl
    · rw [map_mul, aux_iff_lem_1830.1 (show idealDef_9 _ r 1 from fun p q => (m _).1 ?_), map_one, one_mul]
      exact Set.mem_of_eq_of_mem (congrFun₂ (show π.mapMatrix (r - 1) = _ by rw [map_sub, r2, map_one, add_sub_cancel_left]) p q)
        (aux_lem_9852 (fun i => v1.2 i trivial) p q)) h0 ((pow_one I).symm ▸ h1)
  refine ⟨h, a, b, sub_eq_zero.1 (Matrix.ext fun p q => IsHausdorff.haus' (I := I) _ fun j => SModEq.zero.2 ?_)⟩
  obtain ⟨h', c1, c2⟩ := c j
  rw [smul_eq_mul, Ideal.mul_top]
  refine aux_iff_lem_1830.2 ?_ p q
  rw [map_mul, map_mul, ← aux_iff_lem_1830.1 c2, ← aux_iff_lem_1830.1 (show idealDef_9 _ (σ.mapMatrix h') (σ.mapMatrix h) from fun p q => Set.mem_of_eq_of_mem (map_sub σ _ _).symm (Ideal.mem_comap.1 (sp j (c2 p q)))),
    ← map_mul, ← map_mul]
  exact aux_iff_lem_1830.1 fun p q => Ideal.pow_le_pow_right j.le_succ (c1 p q)
omit γ δ

def aux_sym_225 (τ : R →+* R) (g : aux_sym_5046 n R) : ℕ → aux_sym_5046 n R
  | 0 => 1
  | m + 1 => g * τ.mapMatrix (aux_sym_225 τ g m)
theorem aux_eq_lem_14612 (τ : R →+* R) (g : aux_sym_5046 n R) (m) : aux_sym_225 τ g m = ((List.range m).map fun j => g.map (τ ^ j : R →+* R)).prod := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [aux_sym_225, ih, map_list_prod, List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, List.map_map]
    exact congrArg (fun f => g * ((List.range m).map f).prod) (funext fun j => by simp only [Function.comp, Nat.succ_eq_add_one, pow_succ']; rfl)
theorem eq_of_ring_hom_lem_119 {A : Type} [CommRing A] {φ : R →+* A} {σ τ} (e : RingHom.comp τ φ = φ.comp σ) (g : aux_sym_5046 n R) (m) :
    φ.mapMatrix (aux_sym_225 σ g m) = aux_sym_225 τ (φ.mapMatrix g) m := by
  induction m with
  | zero => exact map_one _
  | succ m ih => rw [aux_sym_225, aux_sym_225, map_mul, aux_decl_370, ← e, ← aux_decl_370, ih]
theorem eq_of_ring_hom_lem_38 (τ : R →+* R) (e : θ * θ' = 1) (m) : aux_sym_225 τ (θ * g * τ.mapMatrix θ') m = θ * aux_sym_225 τ g m * (τ ^ m).mapMatrix θ' := by
  induction m with
  | zero => exact (((congrArg₂ _ (mul_one θ) rfl)).trans e).symm
  | succ m ih =>
    rw [aux_sym_225, aux_sym_225, ih, mul_assoc _ (τ.mapMatrix θ'), ← map_mul, ← mul_assoc θ', ← mul_assoc θ', mul_eq_one_comm.1 e, one_mul, map_mul, pow_succ', ← mul_assoc,
      mul_assoc θ]
    rfl
theorem aux_lem_26748 (reg : auxDef_9754) : auxDef_3080 := fun n l H σ => by
  obtain ⟨c1, c0, h1⟩ := aux_le_lem_7946 reg σ
  obtain ⟨c2, -, h2⟩ := σ.aux_sym_9587
  refine ⟨c1 + c2, by omega, fun Λ O _ _ _ _ τ e ζ ok aux_sym_538 pr aux_sym_7014 t1 t2 g hg hn => ?_⟩
  obtain ⟨γ, δ⟩ := h2 _ le_add_self O ok.unit'
  obtain ⟨γ', δ', aux_sym_5923⟩ := h1 _ le_self_add _ (map_natCast (residue O) _ ▸ ok.unit'.map (residue O))
  have aux_sym_9222 : (RingHom.id _).comp (residue O) = (residue O).comp τ := RingHom.ext fun a => (Ideal.Quotient.eq.2 (t2 a)).symm
  have e0 : (e : ResidueField O) ≠ 0 := (map_natCast (residue O) _ ▸ aux_sym_538.map (residue O)).ne_zero
  have : NeZero e := ⟨fun f => e0 (by simp [f])⟩
  rw [← aux_eq_lem_14612] at hn
  obtain ⟨h, a1, _, a2, u, a3, aux_sym_6438, aux_sym_6135⟩ := γ'.aux_sym_1344 δ' (aux_sym_5923 Λ) (aux_sym_6413 _ γ.two hg)
  obtain ⟨z, -, rfl⟩ := aux_sym_10.aux_sym_5469.1 a2
  obtain ⟨-, aux_sym_8407, aux_sym_6691⟩ := γ'.aux_eq_lem_4591 (one_mem _) (pow_mem a2 e) (pow_mem a3 e) (by
    have q : ∀ m, aux_sym_225 (RingHom.id _) ((residue O).mapMatrix g) m = (residue O).mapMatrix g ^ m := fun m =>
      m.rec rfl fun m ih => by rw [aux_sym_225, ih, pow_succ']; rfl
    rw [one_mul, ← Commute.mul_pow aux_sym_6135, ← (γ'.aux_lem_22736 a1).1.mul_left_inj, ← (SemiconjBy.pow_right aux_sym_6438 e).eq, ← q, ← eq_of_ring_hom_lem_119 aux_sym_9222, hn, map_one, mul_one, one_mul])
  obtain rfl : u = 1 := sub_eq_zero.1 (aux_eq_zero_lem_1022 (H := H) (S := Λ) (ν := 1) fun j => j.rec (γ'.aux_sym_2245.1 a3).2 fun j ih => by
    have := aux_sym_5843 (aux_lem_5778 (aux_sym_10.aux_mem_lem_19 Λ) (sum_mem fun i (_ : i ∈ Finset.range e) => (γ'.aux_sym_2245.1 (pow_mem a3 i)).2) ih) (show j + 1 ≤ _ by omega)
    rwa [Finset.sum_sub_distrib, sub_mul, geom_sum_mul, aux_sym_6691, sub_self, zero_sub, neg_mem_iff, Finset.sum_const, Finset.card_range, smul_mul_assoc,
      one_mul, ← Nat.cast_smul_eq_nsmul (ResidueField O), Submodule.smul_mem_iff _ e0] at this)
  choose ν _ hν using fun j => pr.eq_pow_of_pow_eq_one (ξ := (z j).1) (by
    obtain ⟨b, f⟩ := σ.base.1 j
    simpa [aux_sym_10.aux_sym_2003, diagonal_pow, f, aux_sym_10.aux_eq_lem_6988] using congrFun₂ aux_sym_8407 b b)
  replace a1 := aux_lem_1765 _ γ.two residue_surjective a1
  obtain ⟨h, a1, rfl⟩ := a1
  have aux_sym_619 : Units.map τ ζ = ζ := Units.ext (Units.mul_inv_eq_one.1 (sub_eq_zero.1 ((isUnit_of_map_unit (residue O) _ (by
      have : residue O (τ ζ * ζ⁻¹.1) = 1 := by rw [map_mul, ← RingHom.comp_apply _ τ, ← aux_sym_9222, RingHom.id_comp, ← map_mul, ζ.mul_inv, map_one]
      simpa only [map_sum, map_pow, this, one_geom_sum] using e0.isUnit)).mul_right_eq_zero.1 ((geom_sum_mul (τ ζ * ζ⁻¹.1) e).trans (by
        rw [mul_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, inv_pow, aux_sym_7014]; simp)))))
  obtain ⟨d, d1, d2, d3, aux_sym_5663⟩ : ∃ d, d = H.aux_sym_9569 (fun j => ν j) ζ ∧ d ∈ G H Λ ⊤ ∧ τ.mapMatrix d = d ∧ d ^ e = 1 :=
    ⟨_, rfl, aux_lem_7219 (aux_sym_10.subring_mem_lem_12 _ _), by rw [aux_sym_10593, aux_sym_619], by rw [aux_lem_31648, aux_sym_7014, aux_lem_29525]⟩
  obtain ⟨d', aux_sym_6133, aux_sym_7310, -⟩ := γ.aux_lem_3476 d2
  obtain ⟨k, aux_sym_5336, -, aux_sym_5555⟩ := γ.aux_sym_8473 δ (maximalIdeal O) τ (fun a b => by simpa using add_mem (t2 a) b) (γ.aux_le_lem_5300 d2).1 aux_sym_7310
    (fun _ a => aux_sym_3569 (γ.aux_le_lem_5300 d2).2 a (aux_sym_10.aux_mem_lem_19 Λ)) (mul_mem hg aux_sym_6133) (fun A _ _ J ρ sj r1 _ aux_sym_1252 aux_sym_8663 y aux_sym_2778 p p' p1 p2 => by
      have h_step_33093 := γ.map (algebraMap O A)
      have s2 := aux_sym_6413 (algebraMap O A) γ.two d2
      have aux_sym_7098 := congrArg (algebraMap O A).mapMatrix d3
      have aux_sym_9858 := congrArg (algebraMap O A).mapMatrix aux_sym_5663
      have aux_sym_4813 := eq_of_ring_hom_lem_38 (g := (algebraMap O A).mapMatrix g) ρ p1 e
      rw [p2, ← eq_of_ring_hom_lem_119 r1, hn, map_one, mul_one, show ρ ^ e = 1 from RingHom.ext (sj.forall.2 fun a => by
        rw [RingHom.coe_pow, ← Function.Semiconj.iterate_right (fun a => (RingHom.congr_fun r1 a).symm) e a, ← RingHom.coe_pow, t1]; rfl)] at aux_sym_4813
      rw [aux_decl_370, ← r1, ← aux_decl_370] at aux_sym_7098
      rw [map_pow, map_one] at aux_sym_9858
      generalize (algebraMap O A).mapMatrix d = D at *
      let S : ℕ → aux_sym_3583 n A := fun m => m.rec 0 fun _ v => y + D *ᵥ (ρ ∘ v)
      have S1 : ∀ m, S m ∈ submoduleDef_129 H Λ J ∧ aux_sym_225 ρ ((1 + ad H.L A y) * D) m = (1 + ad H.L A (S m)) * D ^ m := fun m =>
        m.rec ⟨zero_mem _, by simp [aux_sym_225, S, aux_eq_zero_lem_1359]⟩ fun m ih =>
          have a := mem_of_ring_hom_lem_30 ρ aux_sym_8663 (fun _ a => aux_sym_3569 (h_step_33093.aux_le_lem_5300 s2).2 a (aux_sym_10.aux_mem_lem_19 Λ)) ih.1
          ⟨add_mem aux_sym_2778 a, by
            rw [aux_sym_225, ih.2, map_mul, map_pow, aux_sym_7098, map_add, map_one, aux_eq_lem_10227, mul_assoc, ← mul_assoc D, mul_add, (h_step_33093.aux_le_lem_5300 s2).1, mul_one,
              ← one_add_mul, ← mul_assoc, ← mul_assoc, aux_lem_8164 aux_sym_1252 aux_sym_2778 a, mul_assoc, pow_succ']⟩
      have aux_sym_7370 : S e = 0 := h_step_33093.inj (add_eq_left.1 (((S1 e).2.trans (by rw [aux_sym_9858, mul_one])).symm.trans (aux_sym_4813.trans p1)))
      obtain ⟨r, hr⟩ := (map_natCast (algebraMap O A) e ▸ aux_sym_538.map (algebraMap O A)).exists_left_inv
      have aux_sym_9301 := (Finset.sum_range_succ S e).symm.trans (Finset.sum_range_succ' S e)
      rw [aux_sym_7370, show S 0 = 0 from rfl, add_zero, add_zero] at aux_sym_9301
      refine ⟨-r • ∑ m ∈ Finset.range e, S m, Submodule.smul_mem _ _ (sum_mem fun m _ => (S1 m).1), ?_⟩
      rw [show ρ ∘ (-r • ∑ m ∈ Finset.range e, S m) = -r • ∑ m ∈ Finset.range e, ρ ∘ S m from funext fun i => by
        simp [left_inv_eq_right_inv (show ρ r * e = 1 by rw [← map_natCast ρ, ← map_mul, hr, map_one]) ((mul_comm _ _).trans hr)],
        mulVec_smul, mulVec_sum, aux_sym_9301]
      simp only [S, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_add, ← Nat.cast_smul_eq_nsmul A, smul_smul, neg_mul, hr]
      module) a1 (aux_iff_lem_1830.2 (show (residue O).mapMatrix _ = (residue O).mapMatrix _ by
        rw [map_mul, map_mul, aux_sym_6438, mul_one, aux_decl_370, ← aux_sym_9222, d1, aux_sym_10593, aux_sym_10.aux_eq_lem_8453]
        exact congrArg (aux_sym_10.aux_sym_2003 H · * _) (funext fun j => Units.ext (by simp [← hν]))))
  exact ⟨k, aux_sym_5336, _, d1 ▸ aux_sym_5555⟩

end aux_sym_6671.aux_sym_5566
