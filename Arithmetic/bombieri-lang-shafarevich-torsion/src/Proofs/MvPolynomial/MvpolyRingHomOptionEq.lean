import Proofs.Galois.GaloisIntermediateFieldNumberField17
set_option autoImplicit false

namespace aux_sym_4033.aux_sym_7037
open MvPolynomial
namespace aux_sym_6164
variable {ι κ K L : Type} [Field K] [Field L] (φ : K →+* L) {b c p : ℕ} {y : ι → K}

theorem ev (y : ι → K) (P : MvPolynomial ι ℤ) : aeval (φ ∘ y) P = φ (aeval y P) := (comp_aeval_apply y φ.toIntAlgHom P).symm

theorem aux_sym_7980 (u : Fin p → K) (v : Fin p → Fin p → K) : aux_sym_211 (φ ∘ u) (fun a i => φ (v a i)) = φ (aux_sym_211 u v) := by
  rw [aux_sym_211, aux_sym_211, RingHom.map_det]
  congr 1
  ext a i
  exact (map_div₀ φ _ _).symm

theorem aux_sym_8675 (s ξ : K) (τ u : Fin p → K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)) : aux_sym_7269 (φ s) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (aux_sym_7269 s τ u ξ k) := by
  rcases k with (_ | k) | _ | k | k <;> simp [aux_sym_7269]

theorem aux_sym_8995 (u : K) (τ : ι → K) : (fun o : Option ι => o.elim (φ u) (φ ∘ τ)) = φ ∘ fun o : Option ι => o.elim u τ :=
  _root_.funext fun o => by cases o <;> rfl

variable [Fintype ι]

theorem aux_sym_1604 {t : L} (h : Val b (φ ∘ y) t) : ∃ s, φ s = t := h.elim fun P q => ⟨_, (ev φ y P).symm.trans q.2⟩

theorem val {t : K} : Val b (φ ∘ y) (φ t) ↔ Val b y t := exists_congr fun P => and_congr_right' (by rw [ev, φ.injective.eq_iff])

theorem aux_lem_15407 {t : L} (h : auxDef_11332 b (φ ∘ y) t) : ∃ s, φ s = t := by
  obtain ⟨s, n, u, v⟩ := h
  obtain ⟨s, rfl⟩ := aux_sym_1604 φ u
  obtain ⟨r, e⟩ := aux_sym_1604 φ v
  exact ⟨r / s, by rw [map_div₀, e, mul_div_cancel_left₀ _ n]⟩

theorem aux_sym_10745 {t : K} : auxDef_11332 b (φ ∘ y) (φ t) ↔ auxDef_11332 b y t := by
  refine ⟨fun ⟨s, n, u, v⟩ => ?_, fun ⟨s, n, u, v⟩ => ⟨φ s, (map_ne_zero φ).2 n, (val φ).2 u, by rw [← map_mul]; exact (val φ).2 v⟩⟩
  obtain ⟨r, rfl⟩ := aux_sym_1604 φ u
  exact ⟨r, (map_ne_zero φ).1 n, (val φ).1 u, (val φ).1 (by rw [map_mul]; exact v)⟩

theorem aux_sym_299 (t : K) : aux_sym_9507 b (φ ∘ y) (φ t) ↔ aux_sym_9507 b y t := by
  have s : ∀ a : Fin b → K, ∑ k, φ (a k) * φ t ^ (k : ℕ) = 0 ↔ ∑ k, a k * t ^ (k : ℕ) = 0 := fun a => by
    simp only [← map_pow, ← map_mul, ← map_sum, map_eq_zero]
  refine ⟨fun ⟨a, n, u, v⟩ => ?_, fun ⟨a, n, u, v⟩ => ⟨fun k => φ (a k), fun z => n (_root_.funext fun k => (map_eq_zero φ).1 (congrFun z k)),
    fun k => (val φ).2 (u k), (s a).2 v⟩⟩
  choose r hr using fun k => aux_sym_1604 φ (u k)
  obtain rfl : (fun k => φ (r k)) = a := _root_.funext hr
  exact ⟨r, fun z => n (_root_.funext fun k => (congrArg φ (congrFun z k)).trans (map_zero φ)), fun k => (val φ).1 (u k), (s r).1 v⟩

theorem aux_sym_2410 : aux_sym_311 b (φ ∘ y) ↔ aux_sym_311 b y := forall_congr' fun P => by rw [ev, map_eq_zero]

theorem aux_sym_7262 {u : K} {v : ι → L} (h : AuxNs153 b (φ ∘ y) (φ u) v) (a : ι) : ∃ s, φ s = v a := by
  obtain ⟨R, -, -, n, e⟩ := h
  have e := e a
  rw [aux_sym_8995, ev] at n
  rw [aux_sym_8995, ev, ev] at e
  exact ⟨_, (map_div₀ φ _ _).trans ((div_eq_iff n).2 ((map_neg φ _).trans (neg_eq_of_add_eq_zero_right e)))⟩

theorem aux_sym_196 {u : K} {v : ι → K} : AuxNs153 b (φ ∘ y) (φ u) (fun a => φ (v a)) ↔ AuxNs153 b y u v := exists_congr fun R => by
  rw [aux_sym_8995]
  simp only [ev, ← map_mul, ← map_add, map_eq_zero, map_ne_zero]

theorem aux_sym_5928 {y' : ι → L} {h h' : Fin c → κ → K} {H H' : Fin c → κ → L} (e0 : ∀ i, y' i = φ (y i)) (e1 : ∀ j k, H j k = φ (h j k)) (e2 : ∀ j k, H' j k = φ (h' j k)) :
    AuxNs2555 b y' H H' ↔ AuxNs2555 b y h h' := by
  refine forall_congr' fun k => exists_congr fun N => and_congr_right' (and_congr_right' ?_)
  have e : Sum.elim y' (Sum.elim (fun j => H j (k j)) fun j => H' j (k j)) = φ ∘ Sum.elim y (Sum.elim (fun j => h j (k j)) fun j => h' j (k j)) :=
    _root_.funext fun s => by rcases s with s | s | s; exacts [e0 s, e1 s _, e2 s _]
  have s : ∀ Q : Fin c → K, (N : L) = ∑ j, H j (k j) * φ (Q j) ↔ (N : K) = ∑ j, h j (k j) * Q j := fun Q => by
    rw [← φ.injective.eq_iff, map_natCast, map_sum]
    simp only [e1, map_mul]
  rw [e]
  refine ⟨fun ⟨Q, u, v⟩ => ?_, fun ⟨Q, u, v⟩ => ⟨fun j => φ (Q j), fun j => (val φ).2 (u j), (s Q).2 v⟩⟩
  choose r hr using fun j => aux_sym_1604 φ (u j)
  obtain rfl : (fun j => φ (r j)) = Q := _root_.funext hr
  exact ⟨r, fun j => (val φ).1 (u j), (s r).1 v⟩

end aux_sym_6164
open aux_sym_6164

theorem aux_lem_24800 : AuxNs228 := by
  intro ι K L _ _ _ φ E b p y
  have z : ∀ {s : K}, φ s ≠ 0 ↔ s ≠ 0 := map_ne_zero φ
  have aux_sym_3336 : ∀ (u : Fin p → K) (v : Fin p → Fin p → K), aux_sym_211 (φ ∘ u) (fun a i => φ (v a i)) ≠ 0 ↔ aux_sym_211 u v ≠ 0 := fun u v => by rw [aux_sym_7980, z]
  have e1 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f : K) (i : Option (Fin p)),
      aux_sym_211 (φ ∘ u) (fun a i => φ (v a i)) ^ m / φ f / i.elim 1 (φ ∘ τ) = φ (aux_sym_211 u v ^ m / f / i.elim 1 τ) := fun u τ v m f i => by
    rw [aux_sym_7980]
    cases i <;> simp
  have e2 : ∀ (u τ : Fin p → K) (v : Fin p → Fin p → K) (m : ℕ) (f ξ : K) k,
      aux_sym_7269 ((aux_sym_211 (φ ∘ u) (fun a i => φ (v a i)) * φ ξ) ^ m / φ f) (φ ∘ τ) (φ ∘ u) (φ ξ) k = φ (aux_sym_7269 ((aux_sym_211 u v * ξ) ^ m / f) τ u ξ k) := fun u τ v m f ξ k => by
    rw [aux_sym_7980, ← map_mul, ← map_pow, ← map_div₀, aux_sym_8675]
  have aux_sym_7858 : ∀ (ξ : K) (k : Option (Fin p) ⊕ Option (Fin p ⊕ Fin p)),
      Sum.elim (fun _ => 0) (fun _ => (φ ξ)⁻¹) k = φ (Sum.elim (fun _ => 0) (fun _ => ξ⁻¹) k) := fun ξ k => by cases k <;> simp
  refine ⟨aux_sym_299 φ, fun τ' => ⟨fun ⟨c, lc, m, lm, u', v', aux_sym_444, f', h1, h2, h3, h4, h5, aux_sym_10106, h7⟩ => ?_, ?_⟩⟩
  · choose τ hτ using fun a => aux_lem_15407 φ (h4 a).2
    obtain rfl : φ ∘ τ = τ' := _root_.funext hτ
    obtain ⟨f, rfl⟩ := aux_lem_15407 φ h3
    choose ξ hξ using fun j => aux_lem_15407 φ (h5 j).2.2.1
    obtain rfl : (fun j => φ (ξ j)) = aux_sym_444 := _root_.funext hξ
    choose u hu using fun j i => aux_lem_15407 φ ((h5 j).2.2.2 i).1
    obtain rfl : (fun j => φ ∘ u j) = u' := _root_.funext fun j => _root_.funext (hu j)
    choose v aux_sym_6589 using fun j a i => aux_sym_7262 φ (u := u j i) ((h5 j).2.2.2 i).2 a
    obtain rfl : (fun j a i => φ (v j a i)) = v' := _root_.funext fun j => _root_.funext fun a => _root_.funext (aux_sym_6589 j a)
    exact ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, (aux_sym_2410 φ).1 h1, z.1 h2, (aux_sym_10745 φ).1 h3, fun a => ⟨z.1 (h4 a).1, (aux_sym_10745 φ).1 (h4 a).2⟩,
      fun j => ⟨z.1 (h5 j).1, (aux_sym_3336 _ _).1 (h5 j).2.1, (aux_sym_10745 φ).1 (h5 j).2.2.1, fun i => ⟨(aux_sym_10745 φ).1 ((h5 j).2.2.2 i).1, (aux_sym_196 φ).1 ((h5 j).2.2.2 i).2⟩⟩,
      (aux_sym_5928 φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).1 aux_sym_10106,
      (aux_sym_5928 φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => aux_sym_7858 (ξ j)).1 h7⟩
  · rintro ⟨τ, rfl, c, lc, m, lm, u, v, ξ, f, h1, h2, h3, h4, h5, aux_sym_10106, h7⟩
    exact ⟨c, lc, m, lm, fun j => φ ∘ u j, fun j a i => φ (v j a i), fun j => φ (ξ j), φ f, (aux_sym_2410 φ).2 h1, z.2 h2, (aux_sym_10745 φ).2 h3,
      fun a => ⟨z.2 (h4 a).1, (aux_sym_10745 φ).2 (h4 a).2⟩,
      fun j => ⟨z.2 (h5 j).1, (aux_sym_3336 _ _).2 (h5 j).2.1, (aux_sym_10745 φ).2 (h5 j).2.2.1, fun i => ⟨(aux_sym_10745 φ).2 ((h5 j).2.2.2 i).1, (aux_sym_196 φ).2 ((h5 j).2.2.2 i).2⟩⟩,
      (aux_sym_5928 φ (fun _ => (map_zero φ).symm) (fun j => e1 (u j) τ (v j) m f) fun _ _ => (map_zero φ).symm).2 aux_sym_10106,
      (aux_sym_5928 φ (fun _ => rfl) (fun j => e2 (u j) τ (v j) m f (ξ j)) fun j => aux_sym_7858 (ξ j)).2 h7⟩

end aux_sym_4033.aux_sym_7037
