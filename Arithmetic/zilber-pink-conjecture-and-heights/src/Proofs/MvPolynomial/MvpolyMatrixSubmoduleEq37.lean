import Proofs.MvPolynomial.MvpolyPolyMatrixDefs10

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace aux_sym_6671.aux_sym_67.G
open Matrix Complex MvPolynomial aux_sym_6671.aux_sym_10665 aux_sym_6671.aux_sym_10665.P aux_sym_6671.aux_sym_4702
open aux_sym_6671.aux_sym_298 (AuxStruct68)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 aux_sym_3395)
variable {D D' : AuxStruct54} {c : AuxStruct68 D} {Y : aux_sym_10496} {aux_sym_4077 : complexEventuallyNhdsDef_7} {T : aux_sym_6157} (K : (aux_sym_10990 c Y aux_sym_4077).aux_sym_6097 T)

theorem aux_eq_lem_5864 (s : ℂˣ) (x : T.X) : (K.pt.symm (s • x)).2 = (K.pt.symm x).2 := by
  obtain ⟨⟨t, y⟩, rfl⟩ := K.pt.surjective x
  rw [K.sc, K.pt.symm_apply_apply, K.pt.symm_apply_apply]
theorem aux_sym_10726 (x : T.X) : x = (K.pt.symm x).1 • K.pt (1, (K.pt.symm x).2) := by rw [K.sc, mul_one]; exact (K.pt.apply_symm_apply x).symm
theorem aux_sym_7466 {M : ℕ} {P : T.G → Prop} : (∀ γ ∈ aux_lem_1272.AuxNs34 M, P (K.g γ)) ↔ ∀ g, ∀ γ ∈ D.aux_sym_5807 M, (K.g.symm g).1.1 = aux_sym_3395 γ.1 → P g :=
  ⟨fun h g γ a e => K.g.apply_symm_apply g ▸ h _ (aux_lem_1272.aux_sym_208.2 ⟨γ, a, (one_mul _).trans (e.trans (mul_one _).symm)⟩), fun h g m =>
    let ⟨γ, a, e⟩ := aux_lem_1272.aux_sym_208.1 m; h _ γ a ((congrArg (·.1.1) (K.g.symm_apply_apply g)).trans ((one_mul _).symm.trans (e.trans (mul_one _))))⟩
open scoped Classical in
def aux_sym_1719 (y : aux_sym_3583 D.n ℝ) : D.X := if h : y ∈ D.X then ⟨y, h⟩ else ⟨_, aux_sym_4150⟩
theorem aux_eq_lem_1257 {y : aux_sym_3583 D.n ℝ} (h : y ∈ D.X) : aux_sym_1719 y = ⟨y, h⟩ := dif_pos h
def aux_sym_2701 (J : aux_sym_9608 (D := D) (D' := D) 1 1) (n : c.N = aux_sym_3558 D.L D.y₀) : AuxNs895 T D where
  pr x := (K.pt.symm x).2.1
  mat := (Units.coeHom _).comp ((aux_sym_4202 D).subtype.comp K.g.symm.toMonoidHom)
  im := ⟨(Set.range_subset_iff.2 fun x => (K.pt.symm x).2.2).antisymm fun y h => ⟨K.pt (1, ⟨y, h⟩), congrArg (·.2.1)
    (K.pt.symm_apply_apply _)⟩, fun x x' => ⟨fun e => ⟨(K.pt.symm x').1 * (K.pt.symm x).1⁻¹, by
      rw [mul_smul, inv_smul_eq_iff.2 (aux_sym_10726 K x), show (K.pt.symm x).2 = (K.pt.symm x').2 from Subtype.ext e]
      exact aux_sym_10726 K x'⟩, fun ⟨s, e⟩ => by rw [e, aux_eq_lem_5864]⟩⟩
  inj := ⟨Units.val_injective.comp (Subtype.val_injective.comp K.g.symm.injective), fun α => ⟨fun ⟨g, e⟩ => e ▸ (aux_lem_5810 (K.g.symm g)).aux_decl_212,
    fun ⟨_, _, a, β, b, e, e', _⟩ => ⟨K.g ⟨⟨α, β, e', e⟩, a, b⟩, congrArg (·.1.1) (K.g.symm_apply_apply _)⟩⟩⟩
  eqv g x := by
    obtain ⟨s, e, -⟩ := K.act (K.g.symm g) (K.pt.symm x).2
    rw [K.g.apply_symm_apply] at e
    rw [congrArg (g • ·) (aux_sym_10726 K x), T.aux_sym_1126, aux_eq_lem_5864, ← aux_eq_lem_5864 K s, ← e, K.pt.symm_apply_apply]
    rfl
  op A := (K.op A).trans (exists_congr fun _ => and_congr_right fun _ => aux_sym_7466 K (P := (· ∈ A)))
  can := ⟨K.can.1, K.can.2.trans n⟩
  sec y := K.pt (1, aux_sym_1719 y)
  sc y h := ⟨by rw [K.pt.symm_apply_apply, aux_eq_lem_1257 h], fun g => by
    obtain ⟨s, e, k⟩ := K.act (K.g.symm g) ⟨y, h⟩
    rw [K.g.apply_symm_apply] at e
    exact ⟨s, (congrArg (fun z => K.pt (1, z)) (aux_eq_lem_1257 ((K.g.symm g).2.1.2 y h))).trans (e.trans (by rw [aux_eq_lem_1257 h])),
      k.trans (congrArg (· ^ _) (det_eq_lem_29 c Y _ _))⟩⟩
  aux_sym_4243 M i f p := by
    have q : ∀ {f} (m : f ∈ D.aux_sym_4913), (aux_sym_10990 c Y aux_sym_4077).AuxStruct153 (aux_lem_1272.AuxNs34 M) (T.k * i) (mk m) ↔ D.AuxStruct153 M (T.k * i) f := fun m =>
      aux_iff_lem_414 c Y aux_sym_4077 aux_lem_1272 J m fun y => by rw [aux_lem_7875, Pi.one_apply, inv_one, one_pow, mul_one]; rfl
    refine ⟨fun k => (K.aux_sym_4243 _ ⟨M, p, le_rfl⟩ i _ ((q k.1).2 k)).imp fun l => .imp fun a => .imp fun b e => ⟨fun z => ⟨(e.1 z).1,
      (aux_sym_7466 K (P := fun g => T.ρ g (b z) = b z)).1 (e.1 z).2⟩, fun y h => by rw [aux_eq_lem_1257 h]; exact e.2 ⟨y, h⟩⟩, fun ⟨l, a, b, u, e⟩ => ?_⟩
    choose F hF using K.aux_sym_5811
    replace e : ∀ y : D.X, f y = ∑ z, a z * T.ev (K.pt (1, y)) (b z) := fun y => (e _ y.2).trans (by rw [aux_eq_lem_1257 y.2])
    refine (q (aux_sym_9876 (aux_sym_5526 Finset.univ fun z => (aux_sym_10006 D).smul_mem (aux_mem_lem_1173 (F (b z))) (a z)) fun y h => (e ⟨y, h⟩).trans
      (Finset.sum_congr rfl fun z _ => congrArg (a z * ·) ((eq_of_complex_lem_899 _ h).trans (hF _ _)).symm))).1 fun (g : aux_sym_4202 D) m => (aux_lem_12619 c Y aux_sym_4077 g).2 fun y =>
        (e (g • y)).trans (.trans ?_ (congrArg _ (e y).symm))
    obtain ⟨s, k, k'⟩ := K.act g y
    rw [Finset.mul_sum, pow_mul, ← k'.trans (congrArg (· ^ _) (det_eq_lem_29 c Y g y))]
    refine Finset.sum_congr rfl fun z _ => (congrArg (a z * T.ev · _) k).trans ?_
    have r := T.aux_sym_2867 (K.g g) (b z) (K.pt (1, y))
    rw [show T.ρ (K.g g) (b z) = b z from (aux_sym_7466 K (P := fun g => T.ρ g (b z) = b z)).2 (u z).2 g m] at r
    exact (congrArg (a z * ·) (((u z).1 s _).trans (congrArg (_ * ·) r))).trans (mul_left_comm _ _ _)
theorem aux_lem_153 (J₁ n) {α β j} (h : AuxNs5709 D D' α β) (J : aux_sym_9608 α j) (C : D'.AuxNs171) {M w e : ℕ} (p : 0 < M) (d : 3 ∣ M) (wt : AuxStruct23.aux_sym_7418 D' M (C.θ M) w)
    (k : T.k = w * (e + 1)) : ∃ m, Is (aux_sym_2701 K J₁ n) α C M m ∧ ∃ (ε : m.κ ≃ (Fin (e + 1) → Fin (C.r M))) (s : ℂ), ∀ y ∈ D.X, ∀ i,
      T.ev ((aux_sym_2701 K J₁ n).sec y) (m.z i) = ∏ l, C.θ M (aux_sym_79 α y) (ε i l) * (s * (j y)⁻¹ ^ w) := by
  obtain ⟨s, θ, s0, hθ, b⟩ := aux_sym_8571 c Y aux_sym_4077 h J C p d wt
  obtain ⟨m, ε, m1, aux_sym_1112, aux_sym_9946, aux_sym_3185, E, aux_sym_8362⟩ := K.aux_sym_5355 _ _ _ _ _ e b k
  replace aux_sym_1112 := fun y i => (aux_sym_1112 y i).trans (Finset.prod_congr rfl fun l _ => hθ y (ε i l))
  obtain ⟨ζ, aux_sym_7014, aux_sym_619⟩ := aux_sym_7103.P.aux_sym_168 ((E.finite_toSet.image Subtype.val).insert (C.ζ M)) (Set.forall_mem_insert.2
    ⟨(C.base M p d).2, Set.forall_mem_image.2 fun a _ => mem_algebraicClosure_iff.1 a.2⟩)
  refine ⟨m, ⟨fun g => ((congrArg (· ∈ m.Γ) (K.g.apply_symm_apply g)).to_iff.symm.trans (m1 _)).trans h.aux_sym_208, ⟨e, ε, fun x =>
    ⟨(K.pt.symm x).1 * (s * (j (K.pt.symm x).2.1)⁻¹ ^ w) ^ (e + 1), fun i => (congrArg (T.ev · _) (aux_sym_10726 K x)).trans
      ((m.aux_sym_7014 i _ _).trans ?_)⟩, aux_sym_9946, aux_sym_3185⟩, ζ, (aux_sym_7014.tower_top (A := ℚ)).isAlgebraic, fun σ y y' u a q r => ?_⟩, ε, s, fun y q i =>
        (congrArg (fun z => T.ev (K.pt (1, z)) _) (aux_eq_lem_1257 q)).trans (aux_sym_1112 ⟨y, q⟩ i)⟩
  · beta_reduce
    rw [aux_sym_1112, pow_one, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin, mul_assoc, mul_comm (∏ l, _)]
    rfl
  have aux_sym_7933 : ∀ y : D.X, s * (j y)⁻¹ ^ w ≠ 0 := fun y => mul_ne_zero s0 (pow_ne_zero w (inv_ne_zero (J.nz _ y.2)))
  obtain ⟨Φ, f1, f2, aux_sym_2616⟩ := aux_sym_8362 σ _ _ (fun b t => aux_sym_7103.P.aux_sym_1011 (aux_sym_619 _ (.inr ⟨b, t, rfl⟩)) a) (aux_sym_1274 c Y aux_sym_4077 h J C p d q)
    (fun N => h.le (dvd_mul_right M N)) fun (y y' : D.X) ⟨v, t, t'⟩ => by
      rw [mul_one] at t'
      have := of_complex_lem_674 ((C.ex M σ p d (aux_sym_7103.P.aux_sym_1011 (aux_sym_619 _ (.inl rfl)) a)).2 _ _ v t (aux_sym_2902.aux_lem_30736 t' r)).2.2 ((map_ne_zero σ).2 (aux_sym_7933 y)) (aux_sym_7933 y')
      simp only [← map_mul, ← hθ] at this
      exact this
  refine ⟨Φ, f1, f2, fun N A t l x x' v a b => ?_⟩
  have := aux_sym_2616 N A t (fun γ m => (h.aux_sym_208.1 (h.le (dvd_mul_left N M) m)).elim fun δ k => l _ δ k.1 ((congrArg (α * ·.1.1)
    (K.g.symm_apply_apply γ)).trans k.2)) _ _ (K.pt.symm x).1 (K.pt.symm x').1 ⟨v, a, b⟩
  rwa [Prod.mk.eta, Prod.mk.eta, K.pt.apply_symm_apply, K.pt.apply_symm_apply] at this

theorem aux_lem_23072 (Y : aux_sym_10496) : auxDef_6873 := fun aux_sym_8248 aux_sym_4077 aux_sym_6746 => by
  have aux_sym_2646 : ∀ {D D' : AuxStruct54} {α β}, AuxNs5709 D D' α β → ∃ j, aux_sym_9608 α j ∧ (D = D' → α ≍ (1 : aux_sym_5046 D.n ℚ) → j = 1) := fun h =>
    h.aux_decl_212.elim fun d k => let ⟨j, a, b, c, e, _, f, g⟩ := aux_sym_6746 _ _ d _ k; ⟨j, ⟨a, b, c, f, g⟩, e⟩
  have J₁ : ∀ D : AuxStruct54, aux_sym_9608 (D := D) (D' := D) 1 1 := fun D => (aux_sym_2646 aux_lem_1272).elim fun j k => k.2 rfl .rfl ▸ k.1
  have key : ∀ {D D' : AuxStruct54} {α β j}, AuxNs5709 D D' α β → aux_sym_9608 α j → ∀ (C : D'.AuxNs171) {M w}, 0 < M → 3 ∣ M → AuxStruct23.aux_sym_7418 D' M (C.θ M) w → ∀ e,
      ∃ (c : AuxStruct68 D) (T : aux_sym_6157), c.N = aux_sym_3558 D.L D.y₀ ∧ T.k = w * (e + 1) ∧ Nonempty ((aux_sym_10990 c Y aux_sym_4077).aux_sym_6097 T) := fun {D D' α β j} h J C M w p d wt e => by
    obtain ⟨⟨c, -⟩, c', -⟩ := And.intro (Y.aux_sym_1771 D) (Y.aux_sym_1771 D')
    obtain ⟨_, θ, -, -, m⟩ := aux_sym_8571 c Y aux_sym_4077 h J C p d wt
    obtain ⟨T, k⟩ := aux_sym_8248 (aux_sym_10990 c Y aux_sym_4077) _ ⟨⟨_, w, _, e, θ, m.toAuxStruct50, rfl⟩, aux_sym_56 c Y aux_sym_4077 h J C⟩
    have := (Y.aux_sym_6849 D D' α ⊤ _ h.aux_sym_369 aux_sym_10665.AuxNs317.aux_sym_9307).2.2.1
    rw [Submodule.map_top, LinearMap.range_eq_top.2 fun x => ⟨β *ᵥ x, (mulVec_mulVec _ _ _).trans (by rw [h.2.2.2, one_mulVec])⟩,
      show D.aux_sym_5355 ⊤ D.y₀ = aux_sym_3558 D.L D.y₀ by rw [AuxStruct54.aux_sym_5355, show aux_sym_4713 (⊤ : aux_sym_5898 D.n) = ⊤ from top_unique fun _ _ => L.aux_lem_29828, top_inf_eq]; rfl] at this
    exact ⟨c, T, (Nat.succ.inj (J.wr c c').1).symm.trans ((Y.wz D' M _ _ _ p d (C.base M p d).1 c' _ (h.1.2 _ aux_sym_4150)).1.trans this), k⟩
  refine ⟨fun D l D' C α M aux_sym_7933 h => ?_, fun D C M p d => ?_⟩
  · choose β v using fun i => (h i).1.elim fun _ ⟨_, a, β, b, e, e', _⟩ => (⟨β, a, b, e, e'⟩ : ∃ β, AuxNs5709 D (D' i) (α i) β)
    choose j J _ using fun i => aux_sym_2646 (v i)
    choose w wt using fun i => ((C i).base _ (h i).2.1 (h i).2.2).1.full
    choose e he using fun i => Nat.exists_eq_succ_of_ne_zero (Finset.prod_pos (s := Finset.univ.erase i) fun i _ => (wt i).1).ne'
    replace he : ∀ i, ∏ i, w i = w i * (e i + 1) := fun i => (Finset.mul_prod_erase _ w (Finset.mem_univ i)).symm.trans (congrArg _ (he i))
    obtain ⟨c, T, n, k, ⟨K⟩⟩ := key (v ⟨0, aux_sym_7933⟩) (J _) (C _) (h _).2.1 (h _).2.2 (wt _) (e ⟨0, aux_sym_7933⟩)
    exact ⟨T, aux_sym_2701 K (J₁ D) n, fun i => (aux_lem_153 K _ n (v i) (J i) (C i) (h i).2.1 (h i).2.2 (wt i) (k.trans ((he _).symm.trans (he i)))).imp
      fun _ => And.left⟩
  obtain ⟨w, wt⟩ := (C.base M p d).1.full
  obtain ⟨c, T, n, k, ⟨K⟩⟩ := key aux_lem_1272 (J₁ D) C p d wt 0
  obtain ⟨m, a, ε, s, b⟩ := aux_lem_153 K (J₁ D) n aux_lem_1272 (J₁ D) C p d wt k
  exact ⟨T, _, m, a, (k.trans (mul_one w)).symm ▸ wt, ε.trans (Equiv.funUnique (Fin 1) _), s, fun y q i => (b y q i).trans (by
    simp [aux_lem_7875, mul_comm])⟩

end aux_sym_6671.aux_sym_67.G
