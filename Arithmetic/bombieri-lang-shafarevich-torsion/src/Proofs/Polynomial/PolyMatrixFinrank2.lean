import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.IntermediateField.IntermediateFieldFinrankRingHomLe
set_option autoImplicit false

noncomputable section
namespace aux_sym_3085.P.AuxNs106
open Module Matrix Set
variable {ι T D Y : Type} {u v w : ι → Q}

theorem aux_lem_22373 (h : aux_sym_5591 u v) : aux_sym_5591 v u := h.elim fun c p => ⟨c⁻¹, inv_ne_zero p.1, by rw [p.2, inv_smul_smul₀ p.1]⟩
theorem aux_lem_397 (h : aux_sym_5591 u v) (h' : aux_sym_5591 v w) : aux_sym_5591 u w := by
  obtain ⟨c, p, rfl⟩ := h
  obtain ⟨c', q, rfl⟩ := h'
  exact ⟨c * c', mul_ne_zero p q, smul_smul _ _ _⟩
theorem of_ring_hom_lem_151 (s : Q ≃+* Q) (h : aux_sym_5591 u v) : aux_sym_5591 (s ∘ u) (s ∘ v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨s c, (map_ne_zero s).2 p, funext fun i => map_mul s c (v i)⟩
theorem aux_sym_8620 (h : aux_sym_5591 u v) : aux_sym_5591 (aux_sym_4751 w u) (aux_sym_4751 w v) := by
  obtain ⟨c, p, rfl⟩ := h
  exact ⟨c, p, funext fun i => mul_left_comm (w i.1) c (v i.2)⟩
theorem eq_of_ring_hom_lem_82 {s s' : Q ≃+* Q} (h : aux_sym_5591 (s ∘ u) (s' ∘ u)) (i o : ι) : s (u i / u o) = s' (u i / u o) := by
  obtain ⟨c, p, e⟩ := h
  have e' : ∀ j, s (u j) = c * s' (u j) := congrFun e
  rw [map_div₀, map_div₀, e', e', mul_div_mul_left _ _ p]
variable [Fintype ι]
theorem aux_iff_lem_518 (h : aux_sym_5591 u v) (n : ℕ) (p : AuxStruct153 n ι) : p ⬝ᵥ aux_sym_176 n u = 0 ↔ p ⬝ᵥ aux_sym_176 n v = 0 := by
  obtain ⟨c, c0, rfl⟩ := h
  have e : aux_sym_176 n (c • v) = c ^ n • aux_sym_176 n v := funext fun j => by
    simp only [aux_sym_176, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [e, dotProduct_smul, smul_eq_zero, or_iff_right (pow_ne_zero n c0)]
theorem aux_sym_5213 {y y' : Y → ι → Q} (φ : Y → Y) (h : ∀ z, aux_sym_5591 (y' z) (y (φ z))) (n : ℕ) (A : Set Y) : auxDef_778 n y' A = φ ⁻¹' auxDef_778 n y (φ '' A) :=
  Set.ext fun z => forall_congr' fun p => imp_congr ((forall₂_congr fun a _ => aux_iff_lem_518 (h a) n p).trans
    (forall_mem_image (p := fun a => p ⬝ᵥ aux_sym_176 n (y a) = 0)).symm) (aux_iff_lem_518 (h z) n p)
theorem aux_decl_349 (s : Q ≃+* Q) (w : ι → Q) (n : ℕ) (p : AuxStruct153 n (ι × ι)) : ∃ p' : AuxStruct153 n ι, ∀ u, p ⬝ᵥ aux_sym_176 n (aux_sym_4751 w (s ∘ u)) = s (p' ⬝ᵥ aux_sym_176 n u) := by
  classical
  refine ⟨∑ j, Pi.single (Prod.snd ∘ j) (s.symm (p j * aux_sym_176 n w (Prod.fst ∘ j))), fun u => ?_⟩
  rw [sum_dotProduct, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [single_dotProduct, map_mul, s.apply_symm_apply]
  simp only [aux_sym_176, aux_sym_4751, map_prod, Finset.prod_mul_distrib, Function.comp_apply, mul_assoc]

variable [AddCommGroup T] [AddCommGroup D] {k : aux_sym_789} {R β : ℕ} {x : T → ι → Q} {ξ : D → ι → Q} {τ : D →+ T}

theorem aux_sym_62 (aux_sym_2458 : finrankPrimeDef_3) (aux_sym_7594 : AuxNs6879) (M : AuxNs5612 k R β x ξ τ) (x0 : ∀ a, x a ≠ 0) {s : Q ≃+* Q} {Z l : ℕ} {S : Set T} {t U : ℝ} (aux_sym_4494 : aux_sym_929 x R)
    (aux_sym_5944 : finrank ℚ k + 1 ≤ Z) (aux_sym_10448 : aux_sym_10453 k x S t U) (aux_sym_7136 : ∀ a ∈ AddSubgroup.closure S, aux_sym_9773 k (x a)) (aux_sym_5344 : aux_sym_4578 k s (U / Z)) (pl : l.Prime) {b : T} (hb : l • b = 0)
    (hU : ((Z * l ^ (R + 1) : ℕ) : ℝ) ^ aux_sym_8248 4 R * (t + 1) ≤ U) (h : ∀ n ≤ (Z * l ^ (R + 1)) ^ aux_sym_8248 3 R,
      auxDef_778 n (aux_sym_4166 x s) (aux_sym_92 (AddSubgroup.closure S) b) = auxDef_778 n (aux_sym_4166 x s) (aux_sym_92 (AddSubgroup.closure S) 0)) : b = 0 := by
  classical
  have := M.fd
  have : NeZero l := ⟨pl.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot Q l
  obtain ⟨P, hP, H⟩ := aux_sym_5344
  choose! a σ h1 h2 h3 using H
  choose ρ hρ using aux_sym_7594 ι T D k R β x ξ τ M
  obtain ⟨C, c1, c2⟩ : ∃ C : Finset (T × Q), C.card ≤ l ^ (R + 1) ∧ ∀ (c : T) (γ : Q ≃+* Q), l • c = 0 → (c, γ ζ) ∈ C := by
    have e := aux_sym_4494.2 l pl.pos
    have f := finite_of_encard_le_coe e
    rw [f.encard_eq_coe_toFinset_card, Nat.cast_le] at e
    refine ⟨f.toFinset ×ˢ (Polynomial.nthRoots l (1 : Q)).toFinset, ?_, fun c γ z => Finset.mem_product.2 ⟨f.mem_toFinset.2 z,
      Multiset.mem_toFinset.2 ((Polynomial.mem_nthRoots pl.pos).2 (by rw [← map_pow, hζ.pow_eq_one, map_one]))⟩⟩
    rw [Finset.card_product, pow_succ]
    exact Nat.mul_le_mul e ((Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots l 1))
  have ex : ∀ p, ∃ r : T ≃+ T, p ∈ P → ∀ c, aux_sym_5591 (σ p ∘ x c) (s ∘ x (r c)) := fun p => by
    by_cases m : p ∈ P
    · refine ⟨ρ ((σ p).trans s.symm) fun z e => by rw [RingEquiv.trans_apply, h3 p m z e, s.symm_apply_apply], fun _ c => aux_lem_22373 (aux_lem_397 (of_ring_hom_lem_151 s (hρ _ _ c)) ?_)⟩
      exact ⟨1, one_ne_zero, funext fun i => (s.apply_symm_apply _).trans (one_mul _).symm⟩
    · exact ⟨.refl T, fun m' => (m m').elim⟩
  choose r hr using ex
  have aux_sym_8455 : (0 : ℝ) < Z := Nat.cast_pos.2 (by omega)
  obtain ⟨q, hq, P', aux_sym_3055, aux_sym_2416⟩ := aux_sym_6291 P C (fun p => ((r p).symm b, σ p ζ)) (fun p => Real.log p) (fun p _ => c2 _ _ (by rw [← map_nsmul, hb, map_zero]))
    (div_pos (one_pos.trans_le aux_sym_10448.2.1) aux_sym_8455) c1 hP
  obtain ⟨c, rfl⟩ := (r q).surjective b
  have hc : l • c = 0 := (r q).injective (by rw [map_nsmul, hb, map_zero])
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (x0 c)
  obtain ⟨k', aux_sym_5336, aux_sym_5555, aux_sym_3657, aux_sym_9236, aux_sym_4183⟩ := aux_sym_4696 (k := k) ((finite_range fun i => x c i / x c o).insert ζ) C (fun γ e => (ρ γ e c, γ ζ))
    (fun γ e => c2 _ _ (by rw [← map_nsmul, hc, map_zero])) fun γ e γ' e' z => forall_mem_insert.2 ⟨congrArg Prod.snd z, forall_mem_range.2 fun i =>
      eq_of_ring_hom_lem_82 (aux_lem_397 (aux_lem_22373 (hρ γ e c)) (by rw [show ρ γ e c = ρ γ' e' c from congrArg Prod.fst z]; exact hρ γ' e' c)) i o⟩
  have fx : ∀ g ∈ AddSubgroup.closure S, r q g = g := fun g m => by
    obtain ⟨y, aux_sym_2778, y2⟩ := aux_sym_7136 g m
    have e : σ q ∘ y = s ∘ y := funext fun i => h3 q hq _ (aux_sym_2778 i)
    have e1 := of_ring_hom_lem_151 s.symm (aux_lem_397 (aux_lem_22373 (hr q hq g)) (aux_lem_397 (e ▸ of_ring_hom_lem_151 (σ q) y2) (aux_lem_22373 (of_ring_hom_lem_151 s y2))))
    have e2 : ∀ z : ι → Q, s.symm ∘ s ∘ z = z := fun z => funext fun i => s.symm_apply_apply _
    rw [e2, e2] at e1
    exact M.inj _ _ e1
  have im : ∀ g, (fun z : T × T => (z.1, r q z.2)) '' aux_sym_92 (AddSubgroup.closure S) g = aux_sym_92 (AddSubgroup.closure S) (r q g) := fun g =>
    (image_image _ _ _).trans (image_congr fun z m => by rw [map_add, fx z m])
  have l1 : l ≤ l ^ (R + 1) := Nat.le_self_pow (Nat.succ_ne_zero R) l
  rw [aux_sym_2458 ι T D k R β x ξ τ M k' (σ q) l (Z * l ^ (R + 1)) c ζ S t U aux_sym_5336 aux_sym_3657
    ((add_le_add (aux_sym_9236.trans (Nat.mul_le_mul_left _ c1)) l1).trans ((Nat.succ_mul _ _).ge.trans (Nat.mul_le_mul_right _ aux_sym_5944)))
    ⟨aux_sym_10448.1, aux_sym_10448.2.1, fun g m => ⟨(aux_sym_10448.2.2.1 g m).1.imp fun y e => ⟨fun i => aux_sym_5336 (e.1 i), e.2⟩, (aux_sym_10448.2.2.1 g m).2⟩, aux_sym_10448.2.2.2⟩ hU
    ⟨P', by rw [Nat.cast_mul, ← div_div]; exact aux_sym_3055, fun p m => ⟨a p (aux_sym_2416 p m).1, σ p, h1 p (aux_sym_2416 p m).1, h2 p (aux_sym_2416 p m).1, aux_sym_4183 _ _
      (fun z e => (h3 p (aux_sym_2416 p m).1 z e).trans (h3 q hq z e).symm) (forall_mem_insert.2 ⟨congrArg Prod.snd (aux_sym_2416 p m).2, forall_mem_range.2 fun i =>
        eq_of_ring_hom_lem_82 (aux_lem_397 (hr p (aux_sym_2416 p m).1 c) ?_) i o⟩)⟩⟩ pl hc hζ (aux_sym_5555 (mem_insert _ _))
    ⟨fun i => x c i / x c o, fun i => aux_sym_5555 (mem_insert_of_mem _ ⟨i, rfl⟩), x c o, ho, funext fun i => (mul_div_cancel₀ _ ho).symm⟩ fun n e => ?_, map_zero]
  · have e : (r p).symm (r q c) = (r q).symm (r q c) := congrArg Prod.fst (aux_sym_2416 p m).2
    rw [(r q).symm_apply_apply, (r p).symm_apply_eq] at e
    rw [← e]
    exact aux_lem_22373 (hr q hq c)
  · have f := aux_sym_5213 (y := aux_sym_4166 x s) (y' := aux_sym_4166 x (σ q)) (fun z => (z.1, r q z.2)) (fun z => aux_sym_8620 (hr q hq z.2)) n
    rw [f, f, im, im, map_zero, h n e]

end aux_sym_3085.P.AuxNs106

open aux_sym_3085 aux_sym_3085.P.AuxNs106 Set in
theorem aux_sym_3085.P.aux_decl_255 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (mod : aux_sym_3085.auxDef_229) (aux_sym_9845 : aux_sym_3085.auxDef_3369) (aux_sym_2458 : aux_sym_3085.finrankPrimeDef_3) (aux_sym_5630 : aux_sym_3085.auxDef_5391) (aux_sym_5353 : aux_sym_3085.auxDef_4493) (aux_sym_4609 : aux_sym_3085.auxDef_8517) (aux_sym_7594 : aux_sym_3085.AuxNs6879) : aux_sym_3085.auxDef_3462 := by
  intro ι T D _ _ _ k R β x ξ τ M s Z S t U aux_sym_4494 aux_sym_5944 aux_sym_10448 hU aux_sym_5344 b hb _
  have := M.fd
  obtain ⟨L, G, E, aux_sym_543, -⟩ := mod ι T D k R β x ξ τ M
  have aux_sym_5657 := (aux_sym_9845 ι T x L E.aux_sym_8728).2 k E.aux_sym_9241
  have aux_sym_7136 : ∀ a ∈ AddSubgroup.closure S, aux_sym_9773 k (x a) := fun a m => by
    induction m using AddSubgroup.closure_induction with
    | mem a m => exact (aux_sym_10448.2.2.1 a m).1
    | zero => exact aux_sym_543
    | add a c _ _ p q => exact (aux_sym_5657 a c p q).1
    | neg a _ p => rw [← zero_sub]; exact (aux_sym_5657 0 a aux_sym_543 p).2
  obtain ⟨L', aux_sym_1945⟩ := (aux_sym_5630 ι T x L s E.aux_sym_8728).1
  obtain ⟨Δ, hΔ⟩ : ∃ Δ : AddSubgroup (T × T), (Δ : Set (T × T)) = aux_sym_92 (AddSubgroup.closure S) 0 :=
    ⟨(AddSubgroup.closure S).map ((AddMonoidHom.id T).prod (.id T)), image_congr fun a _ => Prod.ext rfl (add_zero a).symm⟩
  choose H h1 h2 h3 using fun e => aux_sym_5353 (ι × ι) (T × T) (aux_sym_4166 x s) L' Δ e aux_sym_1945
  have m0 : ∀ e, (0, b) ∈ H e := fun e => h2 e fun p z => hb _ p fun a m => z a (h1 e (hΔ.ge m))
  have aux_sym_8426 : 2 ≤ Z := (Nat.succ_le_succ Module.finrank_pos).trans aux_sym_5944
  have key : ∀ l c, l.Prime → l ≤ (4 * (Z * 2 ^ (R + 1)) ^ aux_sym_8248 3 R + β + 2) ^ 2 ^ Fintype.card ι → l • c = 0 → (0, c) ∈ H ((Z * l ^ (R + 1)) ^ aux_sym_8248 3 R) → c = 0 :=
    fun l c pl le z m => by
      have a1 := aux_sym_7488.2.1 4 R
      have a2 := aux_sym_7488.1 4 5 R R (Nat.le_succ 4) le_rfl
      have a3 := aux_sym_7488.1 3 4 R R (Nat.le_succ 3) le_rfl
      have aux_sym_6438 : 2 ≤ aux_sym_8248 4 R := ((by decide : 2 ≤ 65536).trans (Nat.le_add_left _ R)).trans a1
      have aux_sym_6135 : 2 ^ R ≤ aux_sym_8248 5 R := ((Nat.pow_le_pow_left aux_sym_6438 R).trans (Nat.pow_le_pow_right (two_pos.trans_le aux_sym_6438) ((Nat.le_add_right R _).trans a1))).trans
        (up aux_sym_6438 (aux_sym_7488.2.2.1 4 R _ le_rfl))
      have aux_sym_1912 := aux_sym_373 aux_sym_8426 M.le.1 (((Nat.add_le_add_left (by decide : 9 ≤ 65536) R).trans a1).trans a2) (a3.trans a2) a2 aux_sym_6135
        (up (aux_sym_6438.trans a2) (aux_sym_7488.2.2.1 5 R _ le_rfl)) le
      refine AuxNs106.aux_sym_62 aux_sym_2458 aux_sym_7594 M E.aux_sym_8728.ne aux_sym_4494 aux_sym_5944 aux_sym_10448 aux_sym_7136 aux_sym_5344 pl z (le_trans (mul_le_mul_of_nonneg_right ?_ (add_nonneg aux_sym_10448.1 zero_le_one)) hU) fun n e => ?_
      · rw [← Nat.cast_pow, ← Nat.cast_pow]
        exact Nat.cast_le.2 aux_sym_1912
      · have f := h3 _ _ m n e
        rw [hΔ, show (· + ((0 : T), c)) '' aux_sym_92 (AddSubgroup.closure S) 0 = aux_sym_92 (AddSubgroup.closure S) c from
          (image_image _ _ _).trans (image_congr fun a _ => Prod.ext (add_zero a) (congrArg (· + c) (add_zero a)))] at f
        exact f
  have hk : ∀ A : AddSubgroup (T × T), ∃ K : AddSubgroup T, ∀ c, c ∈ K ↔ (0, c) ∈ A := fun A => ⟨A.comap (AddMonoidHom.inr T T), fun _ => Iff.rfl⟩
  generalize aux_sym_8248 3 R = aux_sym_9222 at key
  obtain ⟨K, hK⟩ := hk (H ((Z * 2 ^ (R + 1)) ^ aux_sym_9222))
  have aux_sym_1123 : auxDef_778 (4 * (Z * 2 ^ (R + 1)) ^ aux_sym_9222) x K ⊆ K := fun c m => (hK c).2 (h2 _ fun p z => by
    obtain ⟨p', e⟩ := aux_decl_349 s (x 0) _ p
    exact (e (x c)).trans ((map_eq_zero s).2 (m p' fun a u => (map_eq_zero s).1 ((e (x a)).symm.trans (z (0, a) ((hK a).1 u))))))
  have aux_sym_4889 := aux_sym_4494.1 K (fun c m => aux_sym_1123 (m _)) fun c m z => key 2 c Nat.prime_two
    ((Nat.le_add_left 2 _).trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)) z ((hK c).1 m)
  by_contra aux_sym_3389
  obtain ⟨l, n, pl, le, z, nz⟩ := aux_sym_9431 (aux_sym_4609 ι T x β _ K E.aux_sym_8728.ne M.inj M.cut aux_sym_1123 aux_sym_4889) ((hK b).2 (m0 _)) aux_sym_3389
  refine nz (key l _ pl le z ?_)
  have := nsmul_mem (m0 ((Z * l ^ (R + 1)) ^ aux_sym_9222)) n
  rwa [Prod.smul_mk, smul_zero] at this
