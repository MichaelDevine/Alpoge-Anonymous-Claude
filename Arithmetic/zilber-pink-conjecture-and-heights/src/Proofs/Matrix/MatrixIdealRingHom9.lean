import Proofs.MvPolynomial.MvpolyPolyMatrix172

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.aux_sym_6390
open Matrix aux_sym_4504 aux_sym_4504.K aux_sym_4504.A aux_sym_4504.aux_sym_6424 AuxStruct54
open Lie (AuxNs120)
open aux_sym_7836 (AuxNs4060)
open AuxNs6498 (aux_sym_10430 aux_sym_79 aux_decl_38 Over auxDef_12172)
open Ideal (mem_span_singleton)
open aux_sym_6671.aux_sym_6522 (aux_lem_4758)
variable {p : ℕ} {A B : Type} [CommRing A] [CommRing B]

theorem aux_lem_10706 {n l m m' : ℕ} {H : AuxNs4060 n l} {R R' ι : Type} [CommRing R] [CommRing R'] [Fintype ι] {a : AuxStruct76 n m R} {b : AuxStruct76 n m' R'}
    {x y g} {d : ι → aux_sym_10287 A} {u : A →+* B} {δ : aux_sym_10287 B} {c : ι → B} (k : ∀ f, δ (u f) = ∑ i, u (d i f) * c i)
    (h : ∀ i, derivationRingHomSumDef H a b (d i) x y g) : derivationRingHomSumDef H a b δ (u.comp x) (u.comp y) (g.map u) := by
  have e : ∀ (m : ℕ) (t : Fin m → A) (s : Fin m → aux_sym_3583 n A), ad H.L B (∑ j, δ (u (t j)) • fun r => u (s j r)) =
      ∑ i, c i • (ad H.L A (∑ j, d i (t j) • s j)).map u := fun m t s => by
    simp only [← aux_eq_lem_10227, ← L.aux_sym_8511, ← L.sum_eq_of_finset_lem_161]
    refine congrArg _ (funext fun r => ?_)
    simp only [k, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring)
  refine (congrArg₂ (· + _ * ·) (show _ = ∑ i, c i • (g.map (d i)).map u from Matrix.ext fun i j => by
    simp [k, Matrix.sum_apply, mul_comm]) (e _ _ _)).trans (Eq.trans ?_ (congrArg (· * _) (e _ _ _)).symm)
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, ← smul_add, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_add _ (map_add u)]
  exact congrArg (fun z : aux_sym_5046 n A => c i • z.map u) (h i)

variable {D : AuxStruct54} {𝒞 : D.AuxNs171} [Fact p.Prime] {e : aux_sym_6649 D 𝒞 p} {α β : aux_sym_5046 D.n ℚ} {L L' N : ℕ}
  {a a' c : aux_sym_9729 e L} {b : aux_sym_9729 e L'} {κ κ' : aux_sym_5046 D.n (aux_sym_1633 p)} {y y' : aux_sym_3583 D.n ℝ} {U V : aux_sym_1547 e} {γ : aux_sym_5527 D.n}
theorem aux_lem_1492 : AuxStruct26 D p 1 := ⟨1, Nat.coprime_one_left p, aux_lem_5485⟩
theorem aux_eq_lem_11743 {z} (s : z ∈ U.aux_sym_4509) : (e.ι.comp z).comp U.j = e.ι := by rw [RingHom.comp_assoc, s, RingHom.comp_id]
theorem aux_lem_24945 (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) {x x' Γ} (h : U.aux_sym_10647 {z | ∃ α y, aux_decl_482 e N α y ∧
    AuxNs2322 e N a a' κ α y ((e.ι.comp z).comp x) ((e.ι.comp z).comp x') (Γ.map (e.ι.comp z))}) : AuxNs5395 e N a a' κ U.j x x' Γ :=
  fun i f k => (aux_sym_5086 p _ _ U (aux_sym_8840 w _)).1 _ h i _ fun z s ⟨α, y, o, t⟩ => aux_lem_18726 e.toLoc (by
    have := aux_eq_lem_13763 (e.ι.comp z) U.j x x' Γ f
    rw [aux_eq_lem_11743 s] at this
    rw [map_pow, map_natCast]
    exact (k α y _ _ _ o t).trans this.symm.dvd)
theorem of_ring_hom_lem_78 (w : auxDef_6781) (aux_sym_4847 : mvpolyDetRingHomDef) {x x' Γ} (h : aux_sym_6424 a b x x' Γ) (k : AuxNs4262 p A) (u : U.S →+* A) :
    aux_sym_6424 a b (u.comp x) (u.comp x') (Γ.map u) := fun φ φ' δ =>
  let ⟨_, d, _, c, _⟩ := aux_sym_4847 p _ _ U (aux_sym_8840 w _)
  aux_lem_10706 (c A u δ k.2.toIsHausdorff) fun i => h φ φ' (d i)
theorem aux_sym_2733.pull {x π} (h : aux_sym_2733 a U x) (k : aux_sym_10576 U V π) : aux_sym_2733 a V (π.comp x) :=
  ⟨fun i => (congrArg π (h.1 i)).trans (k.2 i), fun z u => h.2 (z.comp π) ((k.aux_sym_4775 z).trans u)⟩
theorem aux_sym_4940.pull (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) (aux_sym_4847 : mvpolyDetRingHomDef) {x x' Γ π} (F : aux_sym_4940 a N a' κ U x x' Γ) (k : aux_sym_10576 U V π) :
    aux_sym_4940 a N a' κ V (π.comp x) (π.comp x') (Γ.map π) :=
  ⟨⟨F.nb.1.pull k, fun φ l => ((F.nb.2 φ l).map π).imp fun _ u => u.trans (eq_of_ring_hom_lem_158 π).symm⟩,
    ((aux_sym_5086 p _ _ U (aux_sym_8840 w _)).2 V π k).1 _ F.aux_sym_9054, of_ring_hom_lem_78 w aux_sym_4847 F.fl V.pad π⟩
theorem aux_lem_23012 {ξ aux_sym_444 Γ} (h : normDef_41 L κ κ') (t : AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) : AuxNs2322 e N a a' κ' α y ξ aux_sym_444 Γ := ⟨t.1, aux_lem_30736 t.2.1 h, t.2.2⟩
theorem aux_sym_4940.aux_decl_314 {x x' Γ} (F : aux_sym_4940 a N a' κ U x x' Γ) (h : normDef_41 L κ κ') : aux_sym_4940 a N a' κ' U x x' Γ :=
  ⟨F.nb, F.aux_sym_9054.mono fun _ _ ⟨α, y, o, t⟩ => ⟨α, y, o, aux_lem_23012 h t⟩, F.fl⟩
theorem aux_mem_lem_1823 {ξ aux_sym_444 Γ E} (k : ∀ q, aux_sym_2031 q 1 κ) (t : AuxNs2322 e N a a' κ α y' ξ aux_sym_444 Γ) (o : a.aux_sym_7508 ξ y E) :
    ∃ γ ∈ D.aux_sym_5807 L, AuxNs2322 e N a a' κ (α * aux_sym_5088 γ) y ξ aux_sym_444 Γ := by
  obtain ⟨t1, t2, F, F', u, u', w⟩ := t
  obtain ⟨γ, g, rfl, rfl⟩ := ((a.fr _ _ _ o).2.2 _ _).1 u
  refine ⟨γ, g, mul_one (p ^ (2 * N)) ▸ aux_lem_5129 t1 (aux_lem_11085 g), ?_, _, F', o, by rwa [aux_lem_12298, aux_eq_lem_2869], by
    rw [aux_eq_lem_12289, complex_eq_lem_569, ← Matrix.mul_assoc, ← Matrix.smul_mul, w, Matrix.mul_assoc]⟩
  rw [aux_eq_lem_7517]
  exact aux_lem_30736 (aux_lem_707 (fun _ => aux_lem_24390 γ) t2) (by simpa only [mul_one] using aux_lem_25963 k (of_prime_lem_170 g aux_decl_168))
theorem aux_lem_14134 {ξ aux_sym_444 Γ} (l : 3 ∣ L) (k : κ ∈ aux_sym_8795 D p 3) (t : AuxNs2322 e N a a' κ α y ξ aux_sym_444 Γ) : AuxNs6498.Eqv p 3 α 1 :=
  aux_lem_19064 three_pos (aux_lem_30736 (aux_lem_7756 l t.2.1) (by rw [aux_eq_lem_7028]; exact k.2.1))
theorem aux_lem_17054 (h3 : 3 < p) (l : 3 ∣ L) {η g ξ ζ Γ E} (o : Over c a' η g 1) (u : c.aux_sym_7508 ζ y' E)
    (t : AuxNs2322 e N a a' κ α y ξ (ζ.comp η) (g.1.map ζ * Γ)) : AuxNs2322 e N a c κ α y ξ ζ Γ := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨_, r, -⟩ := aux_eq_lem_8421 h3 l o u
  obtain ⟨γ, k, s, -⟩ := ((a'.fr _ _ _ r).2.2 _ _).1 v'
  have u' := aux_lem_27498 k u
  rw [← aux_lem_7875 y', ← s] at u'
  obtain ⟨_, r, q⟩ := aux_eq_lem_8421 h3 l o u'
  rw [aux_lem_7875] at r
  rw [aux_sym_9219 h3 l r v', aux_eq_lem_8533, Matrix.mul_one] at q
  rw [q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc _ _ F, ← Matrix.mul_smul] at w
  have : Invertible ((g.1.map ζ).map e.w.V.subtype) := ((g.isUnit.map ζ.mapMatrix).map e.w.V.subtype.mapMatrix).invertible
  exact ⟨t1, t2, F, _, v, u', Matrix.mul_right_injective_of_invertible _ w⟩
theorem aux_lem_27924 (h3 : 3 < p) (l : 3 ∣ L) (k : γ ∈ D.aux_sym_5807 3) {η g ξ ζ Γ} (o : Over c a' η g (aux_sym_5088 γ)) (t : AuxNs2322 e N a c κ α y ξ ζ Γ) :
    AuxNs2322 e N a a' (aux_sym_4055 p (aux_sym_5088 γ) * κ) (aux_sym_5088 γ * α) y ξ (ζ.comp η) (g.1.map ζ * Γ) := by
  obtain ⟨t1, t2, F, F', v, v', w⟩ := t
  obtain ⟨E, r, q⟩ := aux_eq_lem_8421 h3 l o v'
  exact ⟨one_mul (p ^ (2 * N)) ▸ aux_lem_5129 (aux_lem_11085 k) t1, by rw [aux_eq_lem_7517]; exact aux_lem_25963 (fun _ => aux_lem_24390 γ) t2, F, E, v, by rwa [aux_lem_12298], by
    rw [aux_eq_lem_12289, ← Matrix.mul_assoc, q, Matrix.map_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← w, Matrix.mul_smul]⟩
theorem aux_lem_21888 {s ν} (h : s ∈ aux_sym_10331 e) : AuxNs4985 e.ringHomDef_149 (aux_sym_2935 p e.H e.μ _) (aux_sym_2935 p e.H e.μ _) (s * aux_sym_2809 p e.H e.μ N ν e.W) := by
  rw [AuxNs4985, Matrix.map_mul, h.2, eq_of_ring_hom_lem_414]
  obtain ⟨s, rfl⟩ := aux_eq_lem_5265 h.1
  exact (commute_diagonal _ _).mul_right (commute_diagonal _ _)

def aux_decl_312 : Prop := primeDef_117 fun {_ _ p _} e _ => ∀ L, ∀ a ∈ e.𝒜 L, ∀ (A : Type) [CommRing A] φ (x : a.R →+* A) G ψ, AuxNs4262 p A → Lift p φ →
  AuxNs6498.Lift a ψ → AuxNs3051 e a φ x G → IsUnit (aux_decl_814 e.H e.μ G) → IsUnit (aux_decl_814 e.H e.μ ((e.Φ a ψ).map x))
theorem aux_sym_106 (ty : aux_sym_1345) (aux_sym_3549 : ringHomDef_31) : aux_decl_312 := aux_lem_24481 (toE (toP ty)) <| aux_lem_24481 aux_sym_3549 <| aux_decl_580 fun D C p _ e _ h3 _ aux_sym_3549 _ ty L a m A _ φ x G ψ pa l l' ⟨χ, k, f⟩ u => by
  obtain ⟨Y, t, rfl⟩ := ((aux_sym_3549 L a m).2 χ k).2 ψ l' A φ x G pa l f
  have := ((ty _ _ _ ((aux_sym_3549 L a m).2 ψ l').1 A _ _ _ _ (aux_sym_6671.aux_sym_6522.of_prime_lem_49 aux_decl_168 (by omega) pa) (aux_sym_6671.aux_sym_6522.of_ring_hom_lem_98 l l')).2 Y t).2.1
  refine aux_lem_11361 pa.2 u (mem_span_singleton.1 (Ideal.Quotient.eq.1 ?_))
  rw [← eq_of_ring_hom_lem_158, ← eq_of_ring_hom_lem_158, Matrix.map_mul, show Y.map (Ideal.Quotient.mk (aux_sym_6695 p A)) = (1 : aux_sym_5046 _ A).map (Ideal.Quotient.mk (aux_sym_6695 p A)) from
    Matrix.ext fun i j => Ideal.Quotient.eq.2 (this i j), Matrix.map_one _ (map_zero _) (map_one _), one_mul]
  rfl
def auxDef_6445 : Prop := primeDef_117 fun e _ => auxDef_2781 e fun {L} a => ∀ a' ∈ e.𝒜 L, ∀ N κ U x x' Γ, aux_sym_4940 a N a' κ U x x' Γ → aux_sym_1951 a a' x x' Γ ∧
  ∀ φ, AuxNs6498.Lift a' φ → IsUnit (aux_decl_814 e.H e.μ ((e.Φ a' φ).map x'))
theorem aux_lem_12619 (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) (h : aux_decl_312) (aux_sym_3549 : ringHomDef_31) (fb : aux_sym_10213) (cn : ringHomDef_172) (cm : ringHomDef_86) (aux_sym_638 : aux_sym_8605) : auxDef_6445 :=
  aux_lem_24481 h <| aux_lem_24481 aux_sym_3549 <| aux_lem_24481 (toE (toP fb)) <| aux_lem_24481 (toE (toP cn)) <| aux_lem_24481 (toE (toP cm)) <| aux_lem_24481 aux_sym_638 <|
    aux_decl_580 fun D C p _ e _ h3 _ ⟨E₀, aux_sym_638⟩ _ cm _ cn _ fb _ aux_sym_3549 _ h M c a m a' m' N κ U x x' Γ F => by
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := aux_sym_3549 _ a m
  obtain ⟨⟨φ₁, l₁⟩, k₁⟩ := aux_sym_3549 _ a' m'
  obtain ⟨-, aux_sym_9569, -, h_step_45741, -⟩ := w.2 p e.toLoc
  have ok := (k₀ _ l₀).1
  have h_step_33489 := (k₁ _ l₁).1
  obtain ⟨c1, c2⟩ := cn _ _ _ ok e.W rfl e.ringHomDef_149 U (aux_sym_8840 w _) h_step_45741
  obtain ⟨I, rfl⟩ := c1 x F.nb.1.1 (F.nb.2 _ l₀)
  obtain ⟨⟨⟨u, -⟩, -⟩, -, aux_sym_5959, G, g1, g2⟩ := I.fr
  obtain ⟨⟨G', aux_sym_8244, -⟩, aux_sym_10718⟩ := fb _ _ _ h_step_33489 U.S I.c.φ x' U.pad I.ok.1.pad.2
  have aux_sym_9054 : U.aux_sym_10647 {z | (G' * Γ).map z = (Γ.map I.c.φ * G).map z ∧ AuxNs6441 e.H e.μ (G'.map z)} := F.aux_sym_9054.mono fun z s ⟨α, y, o, t⟩ => by
    obtain ⟨-, x₀, x₁, ε, ε', ν, r, hr, e1, e2, -, aux_sym_7858, ⟨a1, a2, a3⟩, aux_sym_8407, aux_sym_6691, aux_sym_5404⟩ := aux_decl_638 aux_sym_638 c m m' o t
    obtain rfl : z.comp I.x = x₀ := RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun e1 f)
    obtain rfl : z.comp x' = x₁ := RingHom.ext fun f => aux_injective_lem_273 _ (DFunLike.congr_fun e2 f)
    obtain ⟨⟨Z, q, -⟩, -⟩ := fb _ _ _ ok e.W e.ringHomDef_149 (z.comp I.x) aux_sym_9569 h_step_45741
    have v := ((c2 0 I).2 _ _ z Z aux_sym_9569 h_step_45741 q).1 (aux_lem_16016 a1.1 a2 (aux_lem_29681 _) (a3 _ ⟨_, l₀, q⟩))
    have v' := aux_sym_5404 _ ⟨_, l₁, aux_lem_18129 aux_sym_8244 v⟩
    have := aux_lem_2262 (aux_lem_2262 (a3 _ ⟨_, l₀, aux_lem_18129 g1 v⟩) (aux_lem_21888 (N := N) (ν := ν) hr)) (aux_lem_28022 aux_sym_8407.1 v')
    rw [← show Γ.map z = _ from Matrix.map_injective (aux_injective_lem_273 e.toLoc) aux_sym_7858] at this
    refine ⟨?_, aux_lem_16016 aux_sym_8407.1 aux_sym_6691 (aux_lem_29681 _) v'⟩
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, ← RingHom.coe_comp, v]
    exact this
  refine ⟨fun B _ φ z G₁ G₂ pb l ⟨_, l1, f1⟩ ⟨_, aux_sym_1247, f2⟩ => ?_, fun φ l => h _ a' m' _ _ _ G' φ U.pad I.ok.1.pad.2 l ⟨_, l₁, aux_sym_8244⟩
    (aux_lem_23276 (aux_sym_8164 e.toAuxStruct242) U.pad.1 (aux_sym_10718 _ aux_sym_8244).1 fun i j r => aux_sym_5037 (aux_sym_8840 w _) aux_sym_5086 aux_sym_9054 fun z _ o => (o.2 i j r).trans (map_zero z).symm)⟩
  obtain ⟨⟨G₀, aux_sym_6713, -⟩, -⟩ := fb _ _ _ I.ok.1 B φ z pb l
  have u' : IsUnit (I.e⁻¹.map z) := (isUnit_nonsing_inv_iff.2 u).map z.mapMatrix
  have := aux_lem_2262 (aux_lem_28022 u' (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ ok (fun i => aux_lem_9328 u (aux_sym_5959 _)) g1 (aux_lem_28022 u g2) φ z _ _ pb l aux_sym_6713
    ((k₀ _ l1).2 _ l₀ B φ _ _ pb l f1))) (cm _ _ _ I.ok.1 B _ _ _ _ _ _ _ h_step_33489 (fun i => aux_lem_4758 (aux_lem_9328 u (aux_sym_5959 _)) (F.fl _ _ _)) aux_sym_8244
      (aux_lem_2262 (aux_lem_28022 u g2) (aux_sym_8697 (aux_sym_8840 w _) aux_sym_5086 aux_sym_9054 fun _ _ o => o.1)) φ z _ _ pb l aux_sym_6713 ((k₁ _ aux_sym_1247).2 _ l₁ B φ _ _ pb l f2))
  rwa [Matrix.map_mul, mul_nonsing_inv_cancel_right _ _ (aux_sym_1904 u')] at this
def auxDef_9301 : Prop := primeDef_117 fun {D _ p _} e _ => auxDef_2781 e fun a => auxDef_2781 e fun b => ∀ η g β, AuxStruct26 D p β → Over a b η g β → AuxNs2954 p η
theorem aux_lem_23627 (nb : aux_sym_4453) (sp : auxDef_5261) : auxDef_9301 := aux_lem_24481 nb <| aux_lem_24481 sp <| aux_decl_580 fun _ _ _ _ _ _ _ _ sp _ nb M c a m M' c' b m' η g β k o =>
  let ⟨_, ⟨U, x, n, _⟩, _⟩ := nb M c a m
  ((sp M c a m M' c' b m').1 η g β U x k o n).1
theorem aux_sym_2827 (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) (aux_sym_4847 : mvpolyDetRingHomDef) (aux_sym_10091 : aux_sym_8415) (aux_sym_3549 : ringHomDef_31) (aux_sym_6886 : ringHomCoprimeDef_3) (f1 : auxDef_6445) (aux_sym_638 : aux_sym_8605) (hc : ringHomDef_139) (aux_sym_4369 : auxDef_9301) (up : auxDef_14146) : ringHomDef_107 :=
  aux_lem_24481 aux_sym_3549 <| aux_lem_24481 aux_sym_6886 <| aux_lem_24481 f1 <| aux_lem_24481 aux_sym_638 <| aux_lem_24481 hc <| aux_lem_24481 aux_sym_4369 <| aux_lem_24481 up <|
    aux_decl_580 fun D C p _ e _ h3 _ up _ aux_sym_4369 _ hc _ ⟨E₀, aux_sym_638⟩ _ f1 _ aux_sym_6886 _ aux_sym_3549 M aux_sym_3979 a m a' m' N κ U x x' Γ F => by
  have P := aux_lem_24945 w aux_sym_5086 F.aux_sym_9054
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  refine ⟨P, (((aux_sym_6886 _ N a m a' m' κ _ _ x x' Γ).2 P).2.1 U.pad).2, (f1 M aux_sym_3979 a m a' m' N κ U x x' Γ F).1, (f1 M aux_sym_3979 a m a' m' N κ U x x' Γ F).2,
    fun z u => ((hc M aux_sym_3979 a m a' m' N κ).1 _ _ _).2 fun f h => ?_, fun V π => F.pull w aux_sym_5086 aux_sym_4847,
    fun b aux_sym_9404 c aux_sym_9701 γ k η g η' g' o o' A _ z ζ aux_sym_741 aux_sym_3994 => ?_⟩
  · rw [← u, ← aux_eq_lem_13763, aux_sym_5037 (aux_sym_8840 w _) aux_sym_5086 F.aux_sym_9054 (g := 0) fun v s ⟨α, y, o, t⟩ => aux_injective_lem_273 _ ((aux_eq_lem_13763 (e.ι.comp v) _ _ _ _ f).trans (by
      rw [aux_eq_lem_11743 s, h α y _ _ _ (aux_decl_638 aux_sym_638 aux_sym_3979 m m' o t).1 t, map_zero, map_zero])), map_zero]
  obtain ⟨B, _, i, y, h1, h2, h_step_54981, h4⟩ := aux_sym_10091 p _ _ U.S η aux_decl_168 ⟨c.aux_sym_6746, c.aux_sym_7045⟩ (aux_sym_4369 M aux_sym_3979 c aux_sym_9701 M aux_sym_3979 a' m' η g 1 aux_lem_1492 o) x' U.pad.1
  obtain ⟨v, ⟨v1, v2⟩, -⟩ := h4 A z ζ aux_sym_741 aux_sym_3994
  have hm : aux_sym_10576 U (U.up i h1 h2) i := ⟨rfl, fun _ => rfl⟩
  have F' := F.pull w aux_sym_5086 aux_sym_4847 hm
  obtain ⟨⟨φ₀, l₀⟩, k₀⟩ := aux_sym_3549 _ c aux_sym_9701
  have u : IsUnit (g.1.map y) := g.isUnit.map y.mapMatrix
  refine ⟨U.up i h1 h2, i, y, v, hm, v1, v2, h_step_54981, ?_⟩
  rw [← h_step_54981] at F'
  rw [Units.val_mul, Matrix.map_mul, coe_units_inv, aux_lem_25977 (aux_sym_1904 g.isUnit), mul_assoc]
  refine ⟨F'.nb, F'.aux_sym_9054.mono fun s _ ⟨α, r, q, t⟩ => ⟨aux_sym_5088 γ * α, r, aux_lem_4515 k q, ?_⟩, fun φ φ' d => aux_lem_4758 (aux_lem_4758 (F'.fl φ (.id _) d)
    (aux_lem_9328 u (of_ring_hom_lem_64 (k₀ _ l₀).1 o h1 y φ₀ _ d))) (of_ring_hom_lem_64 (k₀ _ l₀).1 o' h1 y φ₀ φ' d)⟩
  obtain ⟨E, n⟩ := t.2.2.elim fun _ t => t.elim fun _ t => up _ a' m' c aux_sym_9701 η g ((e.ι.comp s).comp y) _ _ o t.2.1
  rw [Matrix.map_mul]
  refine aux_lem_27924 h3 l k o' (aux_lem_17054 h3 l o n ?_)
  rwa [← mul_nonsing_inv_cancel_left _ (Γ.map i) (aux_sym_1904 u), Matrix.map_mul] at t

theorem aux_lem_14176 {d} (c : d.Coprime p) (h : aux_sym_10430 D D d β) (k : γ ∈ D.aux_sym_5807 3) : aux_decl_482 e 0 (aux_sym_5088 γ) (aux_sym_79 β D.y₀) :=
  ⟨d, β, aux_sym_5088 γ * β, 1, 0, c, h, one_mul d ▸ aux_lem_5129 (aux_lem_11085 k) h, rfl, ⟨⟨0, aux_lem_5485⟩, fun a _ => one_mulVec a, ⟨0, 0, by simp⟩,
    fun x i l n u v => by
      rw [L.aux_eq_zero_lem_1359, zero_mulVec, eq_comm, smul_eq_zero_iff_left n, Int.cast_eq_zero] at u
      rw [aux_eq_lem_8533, one_mulVec] at v
      rw [u, ← smul_left_injective ℂ n ((one_smul ℂ x).trans v), map_one, zpow_zero]⟩, aux_lem_5485, zero_mem _,
    fun x _ => by rw [L.aux_eq_zero_lem_1359, zero_mulVec], by simp⟩
theorem aux_sym_8248 (w : auxDef_6781) (aux_sym_5086 : aux_sym_7947) (aux_sym_4243 : ringHomDef_107) (on : aux_sym_605) : AuxNs915 := aux_lem_24481 aux_sym_4243 <| aux_lem_24481 on <|
    aux_decl_580 fun D C p _ e _ h3 _ on _ aux_sym_4243 M aux_sym_3979 a m a₁ m₁ a₂ m₂ N κ₁ k₁ κ₂ k₂ U x x₁ x₂ Γ g u F₁ F₂ => by
  refine aux_lem_24945 w aux_sym_5086 (F₁.aux_sym_9054.mono fun z s ⟨α, y, o, t⟩ => ?_)
  obtain ⟨α₂, y₂, -, t₂⟩ := (aux_sym_4243 M aux_sym_3979 a m a₂ m₂ N κ₂ U x x₂ _ F₂).2.2.2.2.1 _ (aux_eq_lem_11743 s)
  obtain ⟨d, β, β', τ, h, cd, hb, hb', rfl, aux_sym_9003, -, -, -, aux_sym_2799⟩ := o
  obtain ⟨t1, t2, E, E₁, v, v₁, w₁⟩ := id t
  obtain ⟨γ₀, -, t₂⟩ := aux_mem_lem_1823 (fun _ => aux_lem_12701 k₂) t₂ v
  obtain ⟨-, s2, E', E₂, v', v₂, w₂⟩ := id t₂
  have l : 3 ∣ 3 * M := dvd_mul_right _ _
  rw [aux_sym_9219 h3 l v' v, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc, ← w₁, Matrix.mul_smul, ← Matrix.mul_assoc] at w₂
  replace w₂ := smul_right_injective _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (by omega))) w₂
  obtain ⟨γ, k, q⟩ := (on N β ⟨d, cd, hb⟩).2 _ _
    ⟨aux_lem_14134 l k₁ t, M, aux_sym_3979, a, m, a₁, m₁, U, x, x₁, _, F₁.aux_decl_314 (aux_lem_4726 t2), z, s, aux_lem_23012 (aux_lem_4726 t2) t⟩
    ⟨aux_lem_14134 l k₂ t₂, M, aux_sym_3979, a, m, a₂, m₂, U, x, x₂, _, F₂.aux_decl_314 (aux_lem_4726 s2), z, s, aux_lem_23012 (aux_lem_4726 s2) t₂⟩
    M aux_sym_3979 a₁ m₁ M aux_sym_3979 a₂ m₂ _ _ E₁ E₂ _ v₁ v₂ (u.map (e.ι.comp z).mapMatrix) w₂
  rw [q] at s2 v₂ w₂
  rw [aux_lem_12298, aux_eq_lem_2933 aux_sym_9003 aux_sym_2799] at v₂
  refine ⟨aux_sym_5088 γ, _, aux_lem_14176 cd hb' k, aux_lem_11085 k, ?_, E₁, E₂, aux_eq_lem_2933 aux_sym_9003 aux_sym_2799 ▸ v₁, v₂, ?_⟩
  · have := aux_lem_707 (aux_iff_lem_890.1 k₁.2.2) (aux_lem_30736 (aux_lem_25963 (fun _ => aux_lem_24390 γ) (aux_lem_4726 t2)) (aux_eq_lem_7517 (p := p) (aux_sym_5088 γ) α ▸ s2))
    rwa [mul_assoc, aux_eq_lem_4967 h3 k₁.1, mul_one] at this
  · have := congrArg (fun z : AuxStruct153 e => z * aux_decl_38 α⁻¹) w₂
    simp only [aux_eq_lem_12289, Matrix.mul_assoc, aux_eq_lem_4216 t1, Matrix.mul_one] at this
    exact (one_smul _ _).trans this

end aux_sym_6671.aux_sym_6390
